"""Publish an authenticated review and reconcile the head-bound Lazyfill check."""

from __future__ import annotations

import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import textwrap
import unicodedata


REPO = "gametheoryinlean/EconCSLib"
REPO_ID = 1256152017
EVENT = "lazyfill-review-v2"
APP_ID = 6182252
CHECK = "Lazyfill / review"
OWNER = "lyw-ops"
OWNER_ID = 181965405
PROTECTED_PREFIXES = (".github/", "scripts/", "review/", "docs/design/", "docs/maintainers/",
                      "docbuild/", "tests/test_review_")
PROTECTED_FILES = {"AGENTS.md", "CONTRIBUTING.md", "docs/design.md", "docs/roadmap.md",
                   "lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json",
                   "docs/knowledge/mdblueprint.yml", "LICENSE", "NOTICE", "tests/test_lazyfill.py"}
SHA = re.compile("[a-f0-9]{40}")
RUBRICS = ("scope", "correctness", "architecture", "reuse", "api-design",
           "proof-quality", "documentation")
LABELS = {"approve": "No material finding", "needs_human": "Needs human review",
          "request_changes": "Changes suggested", "block": "Blocking concern"}
BOT_ID = 368218138  # lazyfill[bot]


def api(path, *, pages=False, data=None):
    args = ["gh", "api", "--hostname", "github.com", f"repos/{REPO}/{path}"]
    env = os.environ.copy()
    token = env.pop("LAZYFILL_TOKEN", None)
    env.pop("LAZYFILL_REPORT_KEY", None)
    if pages:
        args += ["--paginate", "--slurp"]
    if data is not None:
        if pages:
            raise ValueError("Unexpected pagination on write")
        if re.fullmatch(r"pulls/[1-9][0-9]*/requested_reviewers", path):
            if data != {"reviewers": [OWNER]}:
                raise ValueError("Unexpected review recipient")
        elif token and re.fullmatch(r"issues/[1-9][0-9]*/comments|check-runs(?:/[1-9][0-9]*)?", path):
            env["GH_TOKEN"] = token
        else:
            raise ValueError("Unauthorized write or missing installation token")
        method = "PATCH" if path.startswith("check-runs/") else "POST"
        args += ["--method", method, "--input", "-"]
    try:
        response = subprocess.run(args, env=env, check=True, capture_output=True, text=True, timeout=60,
                                  input=json.dumps(data) if data is not None else None)
    except subprocess.CalledProcessError as exc:
        # Never surface arbitrary API bodies, model text, or authentication headers.
        status = re.search(r"\bHTTP ([45][0-9]{2})\b", exc.stderr or "")
        if status:
            print(f"GitHub API returned HTTP {status[1]} for {path}", file=sys.stderr)
        raise
    result = json.loads(response.stdout)
    return [item for page in result for item in page] if pages else result


def signature(payload, key):
    if not re.fullmatch("[a-f0-9]{64}", key):
        raise ValueError("Invalid report key")
    message = json.dumps([REPO, EVENT, payload], sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hmac.new(bytes.fromhex(key), message.encode(), hashlib.sha256).hexdigest()


def protected(pr):
    files = api(f"pulls/{pr['number']}/files?per_page=100", pages=True)
    if not files or len(files) != pr["changed_files"]:
        raise ValueError("Incomplete file list")
    return any(path in PROTECTED_FILES or path.startswith(PROTECTED_PREFIXES)
               for f in files for path in (f["filename"], f.get("previous_filename", "")))


def intent(pr):
    """Bind the mathematical description without forwarding it in the dispatch."""
    fields = [pr["title"], pr.get("body") or ""]
    return hashlib.sha256(json.dumps(fields, ensure_ascii=False).encode()).hexdigest()


def maintainer(user):
    login = user["login"]
    if user["type"] != "User" or not re.fullmatch("[A-Za-z0-9-]+", login):
        return False
    role = api(f"collaborators/{login}/permission")
    # The legacy permission string maps Maintain to Write.
    return (role["user"]["id"] == user["id"]
            and role["role_name"] in ("maintain", "admin"))


def approved(number, head, author_id):
    # GitHub returns reviews in chronological order. A later comment does
    # not replace an opinion, but a dismissal or change request does.
    latest = {}
    for review in api(f"pulls/{number}/reviews?per_page=100", pages=True):
        user = review.get("user")
        if user and user["id"] != author_id and review["state"] not in ("PENDING", "COMMENTED"):
            latest[user["id"]] = review
    return any(r["state"] == "APPROVED" and r["commit_id"] == head and maintainer(r["user"])
               for r in latest.values())


def checks(head):
    """Separate our check so waiting for a human cannot block reevaluation."""
    checks = api(f"commits/{head}/check-runs?filter=latest&per_page=100")
    runs = checks["check_runs"]
    if len(runs) != checks["total_count"]:
        return False, None
    gate = None
    required = {"build", "build_blueprint"}
    for run in runs:
        if run["app"]["id"] == APP_ID and run["name"] == CHECK and run["head_sha"] == head:
            gate = run
            continue
        if (run["head_sha"] != head or run["status"] != "completed"
                or run["conclusion"] not in ("success", "neutral", "skipped")):
            return False, None
        if run["app"]["id"] == 15368 and run["conclusion"] == "success":
            required.discard(run["name"])
    return not required, gate


def command(head):
    return f"/lazyfill approve {head}"


def self_approved(pr, comments, report_id):
    # A maintainer can edit someone else's comment. Only accept a new, unedited
    # comment by this specific author after the bot has published its decision.
    user = pr["user"]
    return (user["id"] == OWNER_ID and user["login"] == OWNER and report_id is not None
            and any(c["id"] > report_id and c.get("user") and c["user"]["id"] == OWNER_ID
                    and c["user"]["type"] == "User" and c["created_at"] == c["updated_at"]
                    and c["body"].strip() == command(pr["head"]["sha"]) for c in comments)
            and maintainer(user))


def marker(number, head, digest):
    return f"<!-- lazyfill:v2:{number}:{head}:{digest} -->"


def matches(pr, number, head):
    return (pr["number"] == number and pr["state"] == "open" and pr["draft"] is False
            and pr["base"]["repo"]["id"] == REPO_ID and pr["base"]["ref"] == "main"
            and pr["head"]["sha"] == head)


def literal(value):
    """Keep all model text on one indented code line, including paths and suggestions."""
    if not isinstance(value, str) or not value.strip():
        raise ValueError("Empty review text")
    value = "".join(" " if unicodedata.category(c) in {"Cc", "Cf"} else c for c in value)
    text = " ".join(value.split()).replace("@", "＠")
    if not text:
        raise ValueError("Invisible review text")
    return text


def validate_identity(payload):
    number, head, base = payload["number"], payload["head"], payload["base"]
    if (type(number) is not int or not 0 < number < 2**63 or not SHA.fullmatch(head)
            or not SHA.fullmatch(base) or not re.fullmatch("[a-f0-9]{64}", payload["intent"])):
        raise ValueError("Invalid report identity")


def render(payload):
    validate_identity(payload)
    number, head, base = payload["number"], payload["head"], payload["base"]
    lines = [marker(number, head, payload["intent"]), "## Lazyfill · PR review", "",
             f"Head `{head}` · Base `{base}`", ""]
    if payload.get("protected") is True and "results" not in payload:
        return "protected", "\n".join(lines)
    results = payload["results"]
    if not isinstance(results, dict) or not results or set(results) != set(RUBRICS[:len(results)]):
        raise ValueError("Unexpected rubrics")
    verdicts = set()
    for index, name in enumerate(RUBRICS[:len(results)]):
        result = results[name]
        verdict, findings = result["verdict"], result["findings"]
        if verdict not in LABELS:
            raise ValueError("Unknown verdict")
        verdicts.add(verdict)
        if (not isinstance(findings, list) or bool(findings) == (verdict == "approve")
                or (verdict == "block" and (index >= 4 or index + 1 != len(results)))):
            raise ValueError("Invalid finding or early stop")
        lines += [f"**{name.replace('-', ' ').capitalize()}** · {LABELS[verdict]}", "",
                  "    " + literal(result["summary"])]
        for item in findings:
            path, line = item["file"], item["line"]
            if type(line) is not int or line < 0 or (path == "" and line):
                raise ValueError("Invalid finding location")
            location = "PR" if path == "" else literal(path)
            if line:
                location += f" L{line}"
            lines += [f"    {location} — " + literal(item["issue"]),
                      "    Evidence — " + literal(item["evidence"]),
                      "    Suggested fix — " + literal(item["fix"])]
        lines.append("")
    if len(results) < len(RUBRICS):
        if verdict != "block":
            raise ValueError("Incomplete review")
        lines.append("Review stopped at a blocking concern. Remaining rubrics were skipped.")
    # Wrap literal text for narrow screens. Every continuation stays in the code block.
    body = "\n".join(textwrap.fill(line, width=84, subsequent_indent="    ")
                     if line.startswith("    ") else line for line in lines)
    if len(body.encode()) > 60000:
        raise ValueError("Oversized review")
    if verdicts & {"block", "request_changes"}:
        return "rejected", body
    return ("uncertain" if "needs_human" in verdicts else "approved"), body


DECISIONS = {
    "approved": "AI approved all seven rubrics",
    "rejected": "Changes required",
    "protected": "Human decision required for protected files",
    "uncertain": "Human decision required for unresolved questions",
}


def receipt(pr):
    return f"v2:{pr['number']}:{intent(pr)}:"


def previous(pr, gate):
    if gate and gate.get("external_id"):
        prefix = receipt(pr)
        value = gate["external_id"]
        if value.startswith(prefix) and value[len(prefix):] in DECISIONS:
            return value[len(prefix):]
    return None


def write_check(pr, gate, decision, passed):
    title = DECISIONS.get(decision, "Waiting for a fresh review")
    if decision == "pending":
        conclusion = None
    elif decision == "rejected":
        conclusion = "failure"
    else:
        conclusion = "success" if passed else None
        title += " · " + ("maintainer confirmed" if passed else "awaiting maintainer")
    url = f"https://github.com/{REPO}/pull/{pr['number']}"
    data = dict(name=CHECK, external_id=receipt(pr) + decision,
                status="completed" if conclusion else "in_progress",
                output=dict(title=title, summary=f"[PR #{pr['number']}]({url}) · {title}."))
    if conclusion:
        data["conclusion"] = conclusion
    if (gate and gate.get("external_id") == data["external_id"]
            and gate["conclusion"] == conclusion and gate["status"] == data["status"]):
        return
    if gate and (gate["status"] != "completed" or conclusion):
        run = api(f"check-runs/{gate['id']}", data=data)
    else:
        run = api("check-runs", data=dict(data, head_sha=pr["head"]["sha"]))
    if run["app"]["id"] != APP_ID or run["head_sha"] != pr["head"]["sha"]:
        raise RuntimeError("Unexpected check identity")


def publish(event, key):
    if (event["action"] != EVENT or event["repository"]["id"] != REPO_ID
            or event["repository"]["full_name"] != REPO or event["sender"]["id"] != OWNER_ID):
        return "untrusted_dispatch"
    payload = event["client_payload"].copy()
    tag = payload.pop("signature", "")
    if not hmac.compare_digest(signature(payload, key), tag) or not maintainer(event["sender"]):
        return "untrusted_dispatch"
    validate_identity(payload)
    number, head = payload["number"], payload["head"]
    pr = api(f"pulls/{number}")
    if (not matches(pr, number, head) or intent(pr) != payload["intent"]
            or pr["base"]["sha"] != payload["base"]):
        return "stale_report"
    green, gate = checks(head)
    if not green:
        return "ci_not_green"
    if payload.get("invalidate") is True:
        if gate and not previous(pr, gate):
            write_check(pr, gate, "pending", False)
        return "pending"
    comments = api(f"issues/{number}/comments?per_page=100", pages=True)
    prefix = marker(number, head, payload["intent"]) + "\n"
    report_id = next((c["id"] for c in comments if c.get("user") and c["user"]["id"] == BOT_ID
                      and c["body"].startswith(prefix)), None)
    if payload.get("refresh") is True:
        decision = previous(pr, gate)
        if not decision or report_id is None:
            if gate and decision:
                write_check(pr, gate, "pending", False)
            return "missing_report"
        body = None
    else:
        decision, body = render(payload)
        if protected(pr) != (decision == "protected"):
            return "wrong_route"
    own = pr["user"]["id"] == OWNER_ID
    passed = decision != "rejected" and (self_approved(pr, comments, report_id)
                                        or approved(number, head, pr["user"]["id"]))
    current = api(f"pulls/{number}")
    if (not matches(current, number, head) or current["base"]["sha"] != payload["base"]
            or intent(current) != payload["intent"] or current["user"]["id"] != pr["user"]["id"]):
        return "stale_report"
    if report_id is None:
        body += "\n\n**" + DECISIONS[decision] + ".**"
        if own and decision != "rejected" and not passed:
            body += (f"\n\n@{OWNER} Please review this revision. To confirm, post this as a new comment."
                     f"\n\n```text\n{command(head)}\n```")
        comment = api(f"issues/{number}/comments", data={"body": body})
        if comment["user"]["id"] != BOT_ID:
            raise RuntimeError("Unexpected comment author")
    if (not own and not passed and decision != "rejected" and previous(pr, gate) is None
            and not any(u["id"] == OWNER_ID for u in current["requested_reviewers"])):
        if event["sender"]["login"] != OWNER:
            raise ValueError("Review recipient changed")
        api(f"pulls/{number}/requested_reviewers", data={"reviewers": [OWNER]})
    write_check(pr, gate, decision, passed)
    if decision == "rejected":
        return "rejected"
    return "confirmed" if passed else "waiting_for_human"


if __name__ == "__main__":
    if (os.environ["GITHUB_EVENT_NAME"] != "repository_dispatch"
            or os.environ["GITHUB_REPOSITORY"] != REPO or os.environ["GITHUB_REF"] != "refs/heads/main"):
        raise SystemExit("Unexpected event, repository or ref")
    result = publish(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text()),
                     os.environ.pop("LAZYFILL_REPORT_KEY"))
    print(result)
    if result in {"untrusted_dispatch", "wrong_route", "missing_report"}:
        raise SystemExit(1)
