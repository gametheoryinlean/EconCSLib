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
import unicodedata
from urllib.parse import quote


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
STATES = {"approve": ("✅", "approved"), "needs_human": ("🔎", "needs human review"),
          "request_changes": ("🟡", "changes requested"), "block": ("🔴", "blocked")}
URL = f"https://github.com/{REPO}"
BOT_ID = 368218138  # lazyfill[bot]


def api(path, *, pages=False, data=None):
    args = ["gh", "api", "--hostname", "github.com", f"repos/{REPO}/{path}"]
    env = os.environ.copy()
    token = env.pop("LAZYFILL_TOKEN", None)
    env.pop("LAZYFILL_REPORT_KEY", None)
    if pages:
        args += ["--paginate", "--slurp"]
    if data is not None:
        if pages or not token:
            raise ValueError("Writes require an installation token and a single target")
        if re.fullmatch(r"pulls/[1-9][0-9]*/requested_reviewers", path):
            if data != {"reviewers": [OWNER]}:
                raise ValueError("Unexpected review recipient")
        elif re.fullmatch(r"pulls/[1-9][0-9]*/comments", path):
            # A new file-level thread on the reviewed commit. Replies and line anchors are refused.
            if (set(data) != {"body", "commit_id", "path", "subject_type"}
                    or data["subject_type"] != "file" or not SHA.fullmatch(data["commit_id"])):
                raise ValueError("Unexpected review thread")
        elif not re.fullmatch(r"issues/[1-9][0-9]*/comments|check-runs(?:/[1-9][0-9]*)?", path):
            raise ValueError("Unauthorized write")
        env["GH_TOKEN"] = token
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


def changed(pr):
    files = api(f"pulls/{pr['number']}/files?per_page=100", pages=True)
    if not files or len(files) != pr["changed_files"]:
        raise ValueError("Incomplete file list")
    return files


def protected(pr):
    files = changed(pr)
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


def marker(number, head, digest, rubric=None):
    """Identify the main report, a rubric thread or a separate supplement."""
    return f"<!-- lazyfill:v2:{number}:{head}:{digest}{':' + rubric if rubric else ''} -->"


def matches(pr, number, head):
    return (pr["number"] == number and pr["state"] == "open" and pr["draft"] is False
            and pr["base"]["repo"]["id"] == REPO_ID and pr["base"]["ref"] == "main"
            and pr["head"]["sha"] == head)


def plain(value):
    """Keep each untrusted value on a single visible line without mentions."""
    if not isinstance(value, str) or not value.strip():
        raise ValueError("Empty review text")
    value = "".join(" " if unicodedata.category(c) in {"Cc", "Cf"} else c for c in value)
    text = " ".join(value.split()).replace("@", "＠")
    if not text:
        raise ValueError("Invisible review text")
    return text


# Emit character references so only the publisher can create GFM markup, links
# or table columns. Escape ampersands too, including pre-encoded input.
ESCAPES = str.maketrans({c: f"&#{ord(c)};" for c in r"&<>|\`*_~[]!#:$"})


def literal(value):
    return plain(value).translate(ESCAPES).replace("www.", "www&#46;")


def location(head, path, line):
    if type(line) is not int or line < 0 or (path == "" and line):
        raise ValueError("Invalid finding location")
    if path == "":
        return "PR"
    suffix = f" L{line}" if line else ""
    if (plain(path) != path or "\\" in path
            or any(part in {"", ".", ".."} for part in path.split("/"))):
        return literal(path) + suffix
    label = literal(path.rsplit("/", 1)[-1]) + suffix
    anchor = f"#L{line}" if line else ""
    return f"[{label}]({URL}/blob/{head}/{quote(path)}{anchor})"


def summary_cell(result, head, title, notes):
    text = plain(result["summary"])
    # The v3 worker prefixes approved summaries with a verified diff location.
    citation = ""
    match = re.fullmatch(r"(.+?) L([1-9][0-9]{0,8}) — (.+)", text)
    if result["verdict"] == "approve" and match:
        citation = " " + location(head, match[1], int(match[2]))
        text = match[3]
    if len(text) > 220:
        # An unapproved rubric carries its full summary in its own review thread.
        if result["verdict"] == "approve":
            notes.extend([f"**{title}** · {literal(text)}{citation}", ""])
        first = re.split(r"(?<=[.!?])\s+", text, maxsplit=1)[0]
        if 60 <= len(first) <= 220:
            text = first
        else:
            end = text.rfind(" ", 60, 220)
            text = text[:end if end >= 0 else 219] + "…"
    return literal(text) + citation


def validate_identity(payload):
    number, head, base = payload["number"], payload["head"], payload["base"]
    if (type(number) is not int or not 0 < number < 2**63 or not SHA.fullmatch(head)
            or not SHA.fullmatch(base) or not re.fullmatch("[a-f0-9]{64}", payload["intent"])):
        raise ValueError("Invalid report identity")


def rubric_title(name):
    return "API design" if name == "api-design" else name.replace("-", " ").capitalize()


def scoreboard(results, head, guide, links):
    """Return the decision, the table and one thread per rubric that is not approved."""
    if not isinstance(results, dict) or not results or set(results) != set(RUBRICS[:len(results)]):
        raise ValueError("Unexpected rubrics")
    rows = ["| | Rubric | State | Summary |", "|---|---|---|---|"]
    notes, verdicts, threads = [], [], []
    for index, name in enumerate(RUBRICS):
        title = rubric_title(name)
        rubric = f"[{title}]({guide}#{name})"
        if name not in results:
            if verdicts[-1] != "block":
                raise ValueError("Incomplete review")
            rows.append(f"| ⚪ | {rubric} | skipped | Stopped after a block. |")
            continue
        result = results[name]
        verdict, findings = result["verdict"], result["findings"]
        if verdict not in STATES:
            raise ValueError("Unknown verdict")
        if (not isinstance(findings, list) or bool(findings) == (verdict == "approve")
                or (verdict == "block" and (index >= 4 or index + 1 != len(results)))):
            raise ValueError("Invalid finding or early stop")
        verdicts.append(verdict)
        icon, state = STATES[verdict]
        summary = summary_cell(result, head, title, notes)
        if findings:
            text = [f"### {icon} {title} — {state}", "", literal(result["summary"]), ""]
            for item in findings:
                source = location(head, item["file"], item["line"])
                text.extend([f"- {source} — {literal(item['issue'])}",
                             f"  - **Evidence** — {literal(item['evidence'])}",
                             f"  - **Suggested fix** — {literal(item['fix'])}"])
            text.extend(["", f"<sub>[{title} rubric]({guide}#{name}) · reviewed at head `{head[:7]}` · "
                             "Lazyfill does not answer replies. Push a commit for a fresh review.</sub>"])
            threads.append((name, [item["file"] for item in findings], text))
            if name in links:
                state = f"[{state}]({links[name]})"
        rows.append(f"| {icon} | {rubric} | {state} | {summary} |")

    where = "Each state below links to the thread with its findings. " if threads else ""
    if "block" in verdicts:
        decision, status = "rejected", "blocked"
        action = "Remaining rubrics were skipped. " + where + "Address them and push a revision."
    elif "request_changes" in verdicts:
        decision, status = "rejected", "changes requested"
        action = where + "Address them and push a revision."
    elif "needs_human" in verdicts:
        decision, status = "uncertain", "human decision needed"
        action = where + "A maintainer must resolve them before confirming this revision."
    else:
        decision, status = "approved", "approved"
        action = "Merging also requires maintainer confirmation."
    count = f"**{verdicts.count('approve')} of {len(RUBRICS)} approved.**"
    lines = [f"## Lazyfill AI review — {status}", "", f"{count} {action}", "", *rows, ""]
    if notes:
        lines.extend(["<details>", "<summary>Full review notes</summary>", "",
                      *notes, "</details>", ""])
    return decision, lines, threads


def report(payload, links=None):
    """Render the scoreboard comment and the review threads it stands on."""
    validate_identity(payload)
    number, head, base = payload["number"], payload["head"], payload["base"]
    # The publishing workflow runs from main. Older PR bases can predate the guide.
    revision = os.environ.get("GITHUB_SHA", "")
    guide = f"{URL}/blob/{revision if SHA.fullmatch(revision) else 'main'}/docs/maintainers/lazyfill.md"
    threads = []
    if payload.get("protected") is True and "results" not in payload:
        decision = "protected"
        lines = ["## Lazyfill — maintainer review only", "",
                 "This PR changes protected files. A maintainer must review it directly. "
                 "No AI rubrics ran.", ""]
    else:
        decision, lines, threads = scoreboard(payload["results"], head, guide, links or {})
    footer = (f"<sub>[PR diff]({URL}/compare/{base}...{head}) "
              f"at head `{head[:7]}` · [Review guide]({guide}) · "
              f"[Current checks]({URL}/pull/{number}/checks)</sub>")
    body = "\n".join([marker(number, head, payload["intent"]), *lines, footer])
    threads = [(name, files, "\n".join([marker(number, head, payload["intent"], name), *text]))
               for name, files, text in threads]
    if any(len(text.encode()) > 60000 for text in [body] + [t[2] for t in threads]):
        raise ValueError("Oversized review")
    return decision, body, threads


def render(payload, links=None):
    """The decision and scoreboard. `links` maps a rubric to its published thread."""
    return report(payload, links)[:2]


def anchor(wanted, files):
    """Pick the changed file a thread hangs on. GitHub accepts only paths in the PR diff."""
    live = sorted(f["filename"] for f in files if f.get("status") != "removed")
    paths = live or sorted(f["filename"] for f in files)
    return next((path for path in wanted if path in paths), paths[0])


def post_threads(pr, payload):
    """Land every thread before the scoreboard that links to it. A retry adopts earlier ones."""
    number, head = pr["number"], pr["head"]["sha"]
    threads = report(payload)[2]
    if not threads:
        return {}
    files = changed(pr)
    posted = api(f"pulls/{number}/comments?per_page=100", pages=True)
    links = {}
    for name, wanted, text in threads:
        prefix = text.split("\n", 1)[0] + "\n"
        thread = next((c for c in posted if c.get("user") and c["user"]["id"] == BOT_ID
                       and c["body"].startswith(prefix)), None)
        if thread is None:
            thread = api(f"pulls/{number}/comments", data=dict(
                body=text, commit_id=head, path=anchor(wanted, files), subject_type="file"))
            if thread["user"]["id"] != BOT_ID:
                raise RuntimeError("Unexpected comment author")
        if type(thread["id"]) is not int:
            raise RuntimeError("Unexpected comment identity")
        links[name] = f"{URL}/pull/{number}#discussion_r{thread['id']}"
    return links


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


def matches_report(pr, payload):
    return (matches(pr, payload["number"], payload["head"])
            and intent(pr) == payload["intent"] and pr["base"]["sha"] == payload["base"])


def reread_pr(pr, payload):
    """Recheck the reviewed revision, description and author just before posting."""
    current = api(f"pulls/{pr['number']}")
    if matches_report(current, payload) and current["user"]["id"] == pr["user"]["id"]:
        return current
    return None


def bot_comment_id(comments, tag):
    return next((c["id"] for c in comments if c.get("user") and c["user"]["id"] == BOT_ID
                 and c["body"].startswith(tag + "\n")), None)


def post_comment(number, body):
    comment = api(f"issues/{number}/comments", data={"body": body})
    if comment["user"]["id"] != BOT_ID:
        raise RuntimeError("Unexpected comment author")


def supplement_body(payload):
    """Render advisory notes separately from all decisions and commands."""
    validate_identity(payload)
    if set(payload) != {"number", "head", "base", "intent", "supplement"}:
        raise ValueError("Mixed supplement and review actions")
    item = payload["supplement"]
    if not isinstance(item, dict) or set(item) != {"model", "notes"}:
        raise ValueError("Invalid supplement")
    model, notes = item["model"], item["notes"]
    if (not isinstance(model, str) or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9 .-]{0,63}", model)
            or not isinstance(notes, dict) or set(notes) != set(RUBRICS)):
        raise ValueError("Invalid model or incomplete notes")
    head = payload["head"]
    tag = marker(payload["number"], head, payload["intent"], "supplement")
    lines = [tag, "## Lazyfill — supplemental AI review", "",
             f"**Model** · {literal(model)} · [Reviewed diff]({URL}/compare/{payload['base']}...{head}) "
             f"at `{head[:7]}`", "",
             "Advisory only. The maintainer decides this PR. These notes leave the review check unchanged.", ""]
    lines.extend(f"- **{rubric_title(name)}** · {literal(notes[name])}" for name in RUBRICS)
    body = "\n".join(lines)
    if len(body.encode()) > 60000:
        raise ValueError("Oversized supplement")
    return tag, body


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
    if not matches_report(pr, payload):
        return "stale_report"
    green, gate = checks(head)
    if not green:
        return "ci_not_green"
    # Parse supplements before any action that can mutate the check.
    supplement = supplement_body(payload) if "supplement" in payload else None
    if payload.get("invalidate") is True:
        if gate and not previous(pr, gate):
            write_check(pr, gate, "pending", False)
        return "pending"
    comments = api(f"issues/{number}/comments?per_page=100", pages=True)
    report_id = bot_comment_id(comments, marker(number, head, payload["intent"]))
    if supplement:
        tag, body = supplement
        if previous(pr, gate) != "protected" or not protected(pr):
            return "wrong_route"
        if report_id is None:
            return "missing_report"
        if bot_comment_id(comments, tag) is not None:
            return "already_supplemented"
        if reread_pr(pr, payload) is None:
            return "stale_report"
        post_comment(number, body)
        return "supplemented"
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
    current = reread_pr(pr, payload)
    if current is None:
        return "stale_report"
    if report_id is None:
        body = render(payload, post_threads(current, payload))[1]
        if own and decision != "rejected" and not passed:
            body += (f"\n\n@{OWNER} Please review this revision. To confirm, post this as a new comment."
                     f"\n\n```text\n{command(head)}\n```")
        post_comment(number, body)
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
