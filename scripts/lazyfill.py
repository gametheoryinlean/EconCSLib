"""Publish a Lazyfill advisory on the official repository from a trusted dispatch."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import textwrap
import unicodedata


REPO = "gametheoryinlean/EconCSLib"
REPO_ID = 1256152017
EVENT = "lazyfill-advisory-v1"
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
    if pages:
        args += ["--paginate", "--slurp"]
    if data is not None:
        if not token or pages or not re.fullmatch(r"issues/[1-9][0-9]*/comments", path):
            raise ValueError("A Lazyfill installation token and a PR comment target are required")
        env["GH_TOKEN"] = token
        args += ["--method", "POST", "--input", "-"]
    response = subprocess.run(args, env=env, check=True, capture_output=True, text=True, timeout=60,
                              input=json.dumps(data) if data is not None else None)
    result = json.loads(response.stdout)
    return [item for page in result for item in page] if pages else result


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


def green(head):
    checks = api(f"commits/{head}/check-runs?filter=latest&per_page=100")
    runs = checks["check_runs"]
    if len(runs) != checks["total_count"]:
        return False
    required = {"build", "build_blueprint"}
    for run in runs:
        if (run["head_sha"] != head or run["status"] != "completed"
                or run["conclusion"] not in ("success", "neutral", "skipped")):
            return False
        if run["app"]["id"] == 15368 and run["conclusion"] == "success":
            required.discard(run["name"])
    return not required


def marker(number, head):
    return f"<!-- lazyfill:v1:{number}:{head} -->"


def posted(number, head):
    return any(c["user"] and c["user"]["id"] == BOT_ID
               and c["body"].startswith(marker(number, head) + "\n")
               for c in api(f"issues/{number}/comments?per_page=100", pages=True))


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


def render(payload):
    number, head, base = payload["number"], payload["head"], payload["base"]
    if (type(number) is not int or not 0 < number < 2**63 or not SHA.fullmatch(head)
            or not SHA.fullmatch(base) or not re.fullmatch("[a-f0-9]{64}", payload["intent"])):
        raise ValueError("Invalid report identity")
    results = payload["results"]
    if not results or set(results) != set(RUBRICS[:len(results)]):
        raise ValueError("Unexpected rubrics")
    lines = [marker(number, head), "## Lazyfill · AI review", "",
             f"Head `{head}` · Base `{base}`", "",
             "Advisory only. Maintainers decide whether to merge.", ""]
    for index, name in enumerate(RUBRICS[:len(results)]):
        result = results[name]
        verdict, findings = result["verdict"], result["findings"]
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
    return body


def publish(event):
    if (event["action"] != EVENT or event["repository"]["id"] != REPO_ID
            or event["repository"]["full_name"] != REPO or not maintainer(event["sender"])):
        return "untrusted_dispatch"
    payload = event["client_payload"]
    body = render(payload)
    number, head = payload["number"], payload["head"]
    if posted(number, head):
        return "already_published"
    if not green(head):
        return "ci_not_green"
    pr = api(f"pulls/{number}")
    if not matches(pr, number, head) or not approved(number, head, pr["user"]["id"]):
        return "no_current_approval"
    current = api(f"pulls/{number}")
    if (not matches(current, number, head) or current["base"]["sha"] != payload["base"]
            or intent(current) != payload["intent"]):
        return "stale_report"
    comment = api(f"issues/{number}/comments", data={"body": body})
    if comment["user"]["id"] != BOT_ID:
        raise RuntimeError("Unexpected comment author. Inspect the PR before retrying.")
    return "published"


if __name__ == "__main__":
    if (os.environ["GITHUB_EVENT_NAME"] != "repository_dispatch"
            or os.environ["GITHUB_REPOSITORY"] != REPO or os.environ["GITHUB_REF"] != "refs/heads/main"):
        raise SystemExit("Unexpected event, repository or ref")
    print(publish(json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())))
