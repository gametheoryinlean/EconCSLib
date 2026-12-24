"""Exercise the publisher with GitHub-shaped fixtures and no network access."""

from copy import deepcopy
from io import StringIO
import os
import unittest
from unittest.mock import patch

from scripts import lazyfill as bot


class LazyfillTest(unittest.TestCase):
    def setUp(self):
        self.user = dict(id=1, login="reviewer", type="User")
        self.sender = dict(id=bot.OWNER_ID, login=bot.OWNER, type="User")
        self.roles = {"reviewer": "maintain", bot.OWNER: "admin"}
        self.head = "a" * 40
        self.repo = dict(id=bot.REPO_ID, full_name=bot.REPO)
        self.pr = dict(number=7, state="open", draft=False, title="A theorem", body=None,
                       user=dict(id=3), changed_files=1, requested_reviewers=[], head=dict(sha=self.head),
                       base=dict(ref="main", repo=self.repo, sha="b" * 40))
        self.current = deepcopy(self.pr)
        self.approval = dict(state="APPROVED", commit_id=self.head, user=self.user)
        self.reviews = [self.approval]
        self.checks = [dict(status="completed", conclusion="success", name=name,
                            head_sha=self.head, app=dict(id=15368))
                       for name in ("build", "build_blueprint")]
        self.comments = []
        self.threads = []
        self.writes = []
        self.files = [dict(filename="Test.lean")]
        self.requests = []
        self.key = "f" * 64
        self.gate = None
        self.results = {name: dict(verdict="approve", summary="Checked.", findings=[])
                        for name in bot.RUBRICS}
        self.payload = dict(number=7, head=self.head, base=self.pr["base"]["sha"],
                            intent=bot.intent(self.pr), results=self.results)
        self.event = dict(action=bot.EVENT, repository=self.repo, sender=self.sender,
                          client_payload=self.payload)
        self.reads = 0
        api = patch.object(bot, "api", side_effect=self.api)
        api.start()
        self.addCleanup(api.stop)

    def api(self, path, *, pages=False, data=None):
        if data is not None:
            if path == "pulls/7/requested_reviewers":
                self.requests.append(data["reviewers"])
                return {}
            if path in ("check-runs", "check-runs/11"):
                gate = dict(id=11, app=dict(id=bot.APP_ID), head_sha=self.head, conclusion=None)
                gate.update(data)
                self.gate = gate
                return gate
            self.writes.append(path)
            if path == "pulls/7/comments":
                self.assertEqual((data["commit_id"], data["subject_type"]), (self.head, "file"))
                self.threads.append(dict(id=200 + len(self.threads), user=dict(id=bot.BOT_ID),
                                         body=data["body"], path=data["path"]))
                return self.threads[-1]
            self.assertEqual(path, "issues/7/comments")
            self.comments.append(dict(id=100, user=dict(id=bot.BOT_ID), body=data["body"]))
            return self.comments[-1]
        elif path == "pulls/7":
            self.reads += 1
            return self.pr if self.reads == 1 else self.current
        elif path == "pulls/7/files?per_page=100":
            self.assertTrue(pages)
            return self.files
        elif path == "pulls/7/reviews?per_page=100":
            self.assertTrue(pages)
            return self.reviews
        elif path == "issues/7/comments?per_page=100":
            self.assertTrue(pages)
            return self.comments
        elif path == "pulls/7/comments?per_page=100":
            self.assertTrue(pages)
            return self.threads
        elif path == f"commits/{self.head}/check-runs?filter=latest&per_page=100":
            runs = self.checks + ([self.gate] if self.gate else [])
            return dict(check_runs=runs, total_count=len(runs))
        elif path.startswith("collaborators/"):
            login = path.split("/")[1]
            return dict(user=self.sender if login == bot.OWNER else self.user,
                        role_name=self.roles[login], permission="write")
        else:
            self.fail(path)

    def publish(self, payload=None):
        data = self.payload if payload is None else payload
        signed = dict(data, signature=bot.signature(data, self.key))
        return bot.publish(dict(self.event, client_payload=signed), self.key)

    def refresh(self):
        return self.publish({k: v for k, v in self.payload.items() if k != "results"} | {"refresh": True})

    def own(self):
        self.reviews = []
        self.current["user"] = self.pr["user"] = self.sender

    def confirm(self, **change):
        comment = dict(id=101, user=self.sender, created_at="now", updated_at="now",
                       body=bot.command(self.head))
        self.comments.append(dict(comment, **change))

    def denied(self):
        self.reads = 0
        self.assertIsNone(self.gate)
        self.assertNotEqual(self.publish(), "confirmed")
        self.assertIsNone(self.gate)
        self.assertEqual(self.comments + self.threads, [])

    def test_one_approval_and_idempotent_retry(self):
        self.reviews.append(dict(self.approval, state="COMMENTED"))
        self.assertEqual(self.publish(), "confirmed")
        self.assertEqual(self.publish(), "confirmed")
        self.assertEqual(len(self.comments), 1)
        self.assertEqual(self.threads, [])
        self.assertIn("## Lazyfill", self.comments[0]["body"])
        self.assertIn(self.head, self.comments[0]["body"])

    def test_no_stale_author_dismissed_bot_or_changed_opinion(self):
        for reviews in ([], [dict(self.approval, commit_id="c" * 40)],
                        [dict(self.approval, user=dict(self.user, type="Bot"))],
                        [dict(self.approval, user=dict(self.user, id=3))],
                        [self.approval, dict(self.approval, state="DISMISSED")],
                        [self.approval, dict(self.approval, state="CHANGES_REQUESTED")]):
            self.reviews = reviews
            self.assertEqual(self.publish(), "waiting_for_human")
            self.assertEqual(self.gate["status"], "in_progress")
        self.assertEqual(self.requests, [["lyw-ops"]])
        self.assertEqual(len(self.comments), 1)

    def test_current_role_of_sender_and_reviewer(self):
        for name in [bot.OWNER]:
            original = self.roles[name]
            for role in ("read", "triage", "write", "custom"):
                self.roles[name] = role
                self.denied()
            self.roles[name] = original
        self.roles["reviewer"] = "write"
        self.assertEqual(self.publish(), "waiting_for_human")
        self.roles["reviewer"] = "admin"
        self.assertEqual(self.publish(), "confirmed")

    def test_other_repo_or_event(self):
        for key, value in (("repository", dict(self.repo, id=42)),
                           ("repository", dict(self.repo, full_name="other/EconCSLib")),
                           ("action", "other")):
            with patch.dict(self.event, {key: value}):
                self.denied()

    def test_changed_or_closed_while_publishing(self):
        for change in [dict(head=dict(sha="c" * 40)), dict(draft=True), dict(state="closed"),
                       dict(base=dict(self.pr["base"], ref="dev")),
                       dict(base=dict(self.pr["base"], sha="c" * 40)),
                       dict(title="Changed"), dict(body="Changed")]:
            with patch.dict(self.current, change):
                self.denied()

    def test_ci_must_match_the_commit_and_app(self):
        for change in (dict(app=dict(id=42)), dict(head_sha="d" * 40),
                       dict(status="queued"), dict(conclusion="failure"),
                       dict(conclusion="skipped"), dict(name="unrelated")):
            with patch.dict(self.checks[0], change):
                self.denied()

    def test_only_bot_marker_counts(self):
        self.comments.append(dict(id=100, user=dict(id=4), body=bot.marker(7, self.head, bot.intent(self.pr)) + "\nforged"))
        self.assertEqual(self.publish(), "confirmed")
        self.assertEqual(len(self.comments), 2)

    def test_incomplete_and_malformed_payloads(self):
        for delta in (dict(results={}), dict(results={"scope": self.results["scope"]}),
                      dict(head="x"), dict(number=True), dict(number="../issues"),
                      dict(results={"other": self.results["scope"]})):
            with patch.dict(self.payload, delta), self.assertRaises(ValueError):
                self.publish()
        self.assertEqual(self.comments, [])

    @patch.dict(os.environ, GITHUB_SHA="c" * 40)
    def test_scoreboard_links_published_guide_and_reviewed_commit(self):
        self.results["api-design"]["summary"] = "Lib/First file.lean L7 — Preserves f."
        decision, body = bot.render(self.payload)
        self.assertEqual(decision, "approved")
        self.assertTrue(body.startswith(bot.marker(7, self.head, bot.intent(self.pr)) + "\n"))
        self.assertIn("## Lazyfill AI review — approved", body)
        self.assertIn("7 of 7 approved", body)
        self.assertEqual(body.count("| approved |"), 7)
        self.assertEqual(bot.report(self.payload)[2], [])
        self.assertNotIn("No material finding", body)
        self.assertNotIn("<details>", body)
        self.assertNotIn("### Findings", body)
        self.assertIn(f"[API design]({bot.URL}/blob/{'c'*40}/docs/maintainers/lazyfill.md#api-design)", body)
        self.assertIn(f"[First file.lean L7]({bot.URL}/blob/{self.head}/Lib/First%20file.lean#L7)", body)
        self.assertIn(f"/compare/{self.payload['base']}...{self.head}", body)

    def test_uncertainty_and_request_are_distinct(self):
        finding = dict(file="Test.lean", line=7, issue="Check citation",
                       evidence="Missing source", fix="Verify definition")
        self.results["documentation"].update(verdict="needs_human", findings=[finding])
        decision, body, threads = bot.report(self.payload)
        self.assertEqual(decision, "uncertain")
        self.assertIn("human decision needed", body)
        self.assertIn("6 of 7 approved", body)
        self.assertIn("| needs human review |", body)
        self.assertNotIn("Evidence", body)
        [(name, files, text)] = threads
        self.assertEqual((name, files), ("documentation", ["Test.lean"]))
        self.assertTrue(text.startswith(bot.marker(7, self.head, bot.intent(self.pr), "documentation") + "\n"))
        self.assertIn("### 🔎 Documentation — needs human review", text)
        self.assertIn(f"/blob/{self.head}/Test.lean#L7", text)
        self.assertIn("**Evidence** — Missing source", text)
        self.assertIn("**Suggested fix** — Verify definition", text)
        self.results["reuse"].update(verdict="request_changes", findings=[dict(finding, file="", line=0)])
        decision, body, threads = bot.report(self.payload)
        self.assertEqual(decision, "rejected")
        self.assertIn("## Lazyfill AI review — changes requested", body)
        self.assertIn("5 of 7 approved", body)
        self.assertEqual([t[0] for t in threads], ["reuse", "documentation"])
        self.assertIn("- PR — Check citation", threads[0][2])
        self.assertNotIn("| skipped |", body)

    def test_threads_land_before_the_scoreboard_that_links_them(self):
        self.files = [dict(filename="Old.lean", status="removed"), dict(filename="B.lean"),
                      dict(filename="A.lean")]
        self.pr["changed_files"] = self.current["changed_files"] = 3
        issue = dict(issue="Gap", fix="Review", evidence="Missing")
        self.results["reuse"].update(verdict="needs_human", findings=[
            dict(issue, file="Elsewhere.lean", line=3), dict(issue, file="B.lean", line=0)])
        self.results["documentation"].update(verdict="request_changes", findings=[
            dict(issue, file="", line=0), dict(issue, file="Old.lean", line=2)])
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual(self.writes[:3], ["pulls/7/comments", "pulls/7/comments", "issues/7/comments"])
        self.assertEqual([t["path"] for t in self.threads], ["B.lean", "A.lean"])
        text = self.comments[0]["body"]
        self.assertIn(f"| [needs human review]({bot.URL}/pull/7#discussion_r200) |", text)
        self.assertIn(f"| [changes requested]({bot.URL}/pull/7#discussion_r201) |", text)
        self.assertIn("links to the thread", text)
        self.assertNotIn("Suggested fix", text)
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual((len(self.threads), len(self.comments)), (2, 1))

    def test_retry_adopts_threads_left_by_an_interrupted_run(self):
        issue = dict(file="Test.lean", line=1, issue="Gap", fix="Review", evidence="Missing")
        for name in ("scope", "reuse"):
            self.results[name].update(verdict="request_changes", findings=[issue])
        landed = bot.report(self.payload)[2][0][2]
        forged = bot.report(self.payload)[2][1][2]
        self.threads = [dict(id=150, user=dict(id=bot.BOT_ID), body=landed, path="Test.lean"),
                        dict(id=151, user=dict(id=4), body=forged, path="Test.lean")]
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual(self.writes[:2], ["pulls/7/comments", "issues/7/comments"])
        self.assertEqual(len(self.threads), 3)
        self.assertIn("#discussion_r150", self.comments[0]["body"])
        self.assertIn("#discussion_r202", self.comments[0]["body"])
        self.assertNotIn("#discussion_r151", self.comments[0]["body"])

    def test_no_scoreboard_without_its_threads(self):
        issue = dict(file="Test.lean", line=1, issue="Gap", fix="Review", evidence="Missing")
        self.results["scope"].update(verdict="request_changes", findings=[issue])
        original = self.api

        def api(path, *, pages=False, data=None):
            result = original(path, pages=pages, data=data)
            return dict(result, user=dict(id=4)) if path == "pulls/7/comments" else result
        with patch.object(bot, "api", side_effect=api), self.assertRaises(RuntimeError):
            self.publish()
        self.assertEqual(self.comments, [])
        self.assertIsNone(self.gate)

    def test_table_and_details_treat_review_text_as_literal(self):
        attack = "@someone |\n</details> ![click](https://example.org) <b>x</b> `x` &lt;"
        self.results["scope"]["summary"] = attack + " z" * 150 + " Last sentence."
        self.results["reuse"].update(verdict="needs_human", findings=[
            dict(file="../escape.md", line=1, issue=attack, evidence=attack, fix=attack)])
        decision, body = bot.render(self.payload)
        self.assertEqual(decision, "uncertain")
        rows = [s for s in body.splitlines() if s.startswith("|")]
        self.assertEqual(len(rows), 9)
        self.assertTrue(all(row.count("|") == 5 for row in rows))
        [(_, _, thread)] = bot.report(self.payload)[2]
        self.assertEqual(thread.count("\n### "), 1)
        self.assertEqual(thread.count("<sub>"), 1)
        for unsafe in ("@someone", "![click]", "https://example", "<b>", "`x`", "&lt;", "/../"):
            self.assertNotIn(unsafe, body)
            self.assertNotIn(unsafe, thread)
        self.assertEqual(body.count("</details>"), 1)
        self.assertNotIn("</details>", thread)
        self.assertGreater(body.index("Last sentence."), body.index("<details>"))
        self.results["reuse"]["summary"] = "y " * 200
        self.assertNotIn("**Reuse** ·", bot.render(self.payload)[1])
        self.results["scope"]["summary"] = "z" * 60000
        with self.assertRaisesRegex(ValueError, "Oversized"):
            bot.render(self.payload)
        self.results["scope"]["summary"] = "Checked."
        self.results["reuse"]["findings"][0]["evidence"] = "z" * 60000
        with self.assertRaisesRegex(ValueError, "Oversized"):
            bot.render(self.payload)

    def test_early_block_and_untrusted_text(self):
        item = dict(file="Test.lean", line=5, issue="Gap", fix="Change lemma", evidence="Line 5")
        self.payload["results"] = dict(scope=dict(verdict="block", findings=[item],
            summary="Untrusted\n\n## fake heading\n@someone\r\n```"))
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual(self.gate["conclusion"], "failure")
        self.assertEqual(self.requests, [])
        text = self.comments[0]["body"]
        self.assertIn("## Lazyfill AI review — blocked", text)
        self.assertEqual(text.count("| skipped | Stopped after a block. |"), 6)
        self.assertEqual(text.count(f"| [blocked]({bot.URL}/pull/7#discussion_r200) |"), 1)
        self.assertIn("Remaining rubrics were skipped", text)
        [thread] = self.threads
        self.assertIn("### 🔴 Scope — blocked", thread["body"])
        self.assertIn("Test.lean L5", thread["body"])
        for body in (text, thread["body"]):
            self.assertNotIn("@someone", body)
            self.assertNotIn("\n## fake", body)

    def test_own_pr_requires_owner_comment_after_report_and_can_revoke(self):
        self.own()
        self.confirm(id=99)
        self.assertEqual(self.publish(), "waiting_for_human")
        self.assertIn(bot.command(self.head), self.comments[-1]["body"])
        self.assertEqual(self.requests, [])
        self.assertEqual(self.gate["status"], "in_progress")
        for fake in [dict(body=bot.command("c" * 40)), dict(body="/lazyfill approve"),
                     dict(body="> " + bot.command(self.head)), dict(user=self.user),
                     dict(user=dict(self.sender, type="Bot")), dict(updated_at="later")]:
            self.confirm(**fake)
            self.assertEqual(self.refresh(), "waiting_for_human")
        self.confirm()
        self.assertEqual(self.refresh(), "confirmed")
        self.assertEqual(self.gate["conclusion"], "success")
        self.comments.pop()
        self.assertEqual(self.refresh(), "waiting_for_human")
        self.assertIsNone(self.gate["conclusion"])

    def test_other_author_cannot_self_approve_even_as_maintainer(self):
        self.current["user"] = self.pr["user"] = self.user
        self.assertEqual(self.publish(), "waiting_for_human")
        self.confirm(user=self.user)
        self.confirm()
        self.assertEqual(self.refresh(), "waiting_for_human")
        self.assertEqual(self.requests, [["lyw-ops"]])
        self.reviews.append(dict(self.approval, user=self.sender))
        self.assertEqual(self.refresh(), "confirmed")
        self.reviews.append(dict(self.approval, user=self.sender, state="DISMISSED"))
        self.assertEqual(self.refresh(), "waiting_for_human")

    def test_review_already_requested(self):
        self.reviews = []
        self.current["requested_reviewers"] = [self.sender]
        self.assertEqual(self.publish(), "waiting_for_human")
        self.assertEqual(self.requests, [])

    def test_protected_exception_verified_including_rename(self):
        self.own()
        manual = dict(self.payload, protected=True)
        del manual["results"]
        self.assertEqual(self.publish(manual), "wrong_route")
        self.files[0]["previous_filename"] = ".github/workflows/build.yml"
        self.assertEqual(self.publish(), "wrong_route")
        self.assertEqual(self.publish(manual), "waiting_for_human")
        self.assertIn("protected files", self.comments[0]["body"])
        self.assertIn("No AI rubrics ran", self.comments[0]["body"])
        self.assertNotIn("| Rubric |", self.comments[0]["body"])
        self.confirm()
        self.assertEqual(self.refresh(), "confirmed")
        self.assertNotIn("AI approved", self.gate["output"]["title"])

    def supplement(self):
        data = {k: v for k, v in self.payload.items() if k != "results"}
        return dict(data, supplement=dict(model="Claude Fable 5.2",
                                         notes={name: "Checked." for name in bot.RUBRICS}))

    def prepare_protected(self):
        self.own()
        self.files[0]["previous_filename"] = ".github/workflows/build.yml"
        data = self.supplement()
        manual = {k: v for k, v in data.items() if k != "supplement"}
        self.assertEqual(self.publish(dict(manual, protected=True)), "waiting_for_human")
        self.writes.clear()
        self.reads = 0
        return data

    def test_supplement_is_literal_idempotent_and_cannot_confirm(self):
        data = self.prepare_protected()
        data["supplement"]["notes"]["scope"] = "@someone\n## Heading [x](https://example.org)"
        tag = bot.marker(7, self.head, data["intent"], "supplement")
        self.comments.append(dict(id=99, user=dict(id=4), body=tag + "\nforged"))
        with patch.object(bot, "write_check") as check:
            self.assertEqual(self.publish(data), "supplemented")
            self.assertEqual(self.publish(data), "already_supplemented")
            check.assert_not_called()
        self.assertEqual(self.writes, ["issues/7/comments"])
        self.assertEqual(self.requests + self.threads, [])
        text = self.comments[-1]["body"]
        self.assertTrue(text.startswith(tag + "\n"))
        self.assertIn("Claude Fable 5.2", text)
        self.assertIn("Advisory only", text)
        self.assertIn(f"/compare/{data['base']}...{self.head}", text)
        self.assertEqual(text.count("\n- **"), 7)
        for unsafe in ("@someone", "## Heading", "https://example.org", "/lazyfill approve"):
            self.assertNotIn(unsafe, text)
        self.assertEqual(self.refresh(), "waiting_for_human")
        self.confirm()
        self.assertEqual(self.refresh(), "confirmed")
        self.comments.pop(0)  # The supplement cannot stand in for the original report.
        self.assertEqual(self.refresh(), "missing_report")
        self.assertIsNone(self.gate["conclusion"])

    def test_supplement_preserves_a_confirmed_protected_decision(self):
        data = self.prepare_protected()
        self.confirm()
        self.assertEqual(self.refresh(), "confirmed")
        with patch.object(bot, "write_check") as check:
            self.assertEqual(self.publish(data), "supplemented")
            check.assert_not_called()
        self.assertEqual(self.gate["conclusion"], "success")
        self.assertEqual(bot.previous(self.pr, self.gate), "protected")

    def test_supplement_requires_bot_report_protected_receipt_and_paths(self):
        self.assertEqual(self.publish(self.supplement()), "wrong_route")
        data = self.prepare_protected()
        with patch.dict(self.gate, external_id=bot.receipt(self.pr) + "approved"):
            self.assertEqual(self.publish(data), "wrong_route")
        with patch.dict(self.files[0], previous_filename="Old.lean"):
            self.assertEqual(self.publish(data), "wrong_route")
        self.comments[0]["user"]["id"] = 4
        self.assertEqual(self.publish(data), "missing_report")
        self.assertEqual(self.writes, [])

    def test_supplement_rechecks_ci_signature_and_revision(self):
        data = self.prepare_protected()
        signed = dict(data, signature=bot.signature(data, self.key))
        signed["supplement"]["model"] = "Another model"
        self.assertEqual(bot.publish(dict(self.event, client_payload=signed), self.key),
                         "untrusted_dispatch")
        with patch.dict(self.checks[0], conclusion="failure"):
            self.assertEqual(self.publish(data), "ci_not_green")
        for delta in (dict(draft=True), dict(state="closed"), dict(user=dict(id=42)),
                      dict(head=dict(sha="c" * 40)), dict(body="Edited"),
                      dict(base=dict(self.pr["base"], sha="c" * 40))):
            self.reads = 0
            with patch.dict(self.current, delta):
                self.assertEqual(self.publish(data), "stale_report")
                self.assertEqual(self.reads, 2)
        self.assertEqual(self.writes, [])

    def test_invalid_supplements_fail_before_any_write(self):
        data = self.prepare_protected()
        item = data["supplement"]
        for field in ("invalidate", "refresh", "protected", "results"):
            with self.assertRaises(ValueError):
                self.publish(dict(data, **{field: True}))
        for bad in (None, {}, dict(item, verdict="approve"), dict(item, model="@someone"),
                    dict(item, notes={}), dict(item, notes=dict(item["notes"], reuse=" ")),
                    dict(item, notes=dict(item["notes"], scope="&" * 15000))):
            with self.assertRaises(ValueError):
                self.publish(dict(data, supplement=bad))
        self.assertEqual(self.writes, [])
        self.assertEqual(self.gate["status"], "in_progress")

    def test_uncertainty_requires_human_and_never_overrides_a_rejection(self):
        self.own()
        issue = dict(file="", line=0, issue="Gap", fix="Review", evidence="Missing")
        self.results["scope"].update(verdict="needs_human", findings=[issue])
        self.assertEqual(self.publish(), "waiting_for_human")
        self.confirm()
        self.assertEqual(self.refresh(), "confirmed")
        self.assertIn("unresolved", self.gate["output"]["title"])
        self.results["documentation"].update(verdict="request_changes", findings=[issue])
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual(self.refresh(), "rejected")
        self.assertEqual(self.gate["conclusion"], "failure")

    def test_no_request_on_changes_and_no_self_approval_on_failure(self):
        self.reviews = []
        issue = dict(file="", line=0, issue="Gap", fix="Review", evidence="Missing")
        self.results["scope"].update(verdict="request_changes", findings=[issue])
        self.assertEqual(self.publish(), "rejected")
        self.assertEqual(self.requests, [])
        self.assertNotIn("@" + bot.OWNER, self.comments[0]["body"])
        self.assertEqual(self.refresh(), "rejected")

    def test_edited_intent_invalidates_previous_success(self):
        self.assertEqual(self.publish(), "confirmed")
        self.current["title"] = self.pr["title"] = "Different claim"
        self.assertEqual(self.refresh(), "stale_report")
        self.assertEqual(self.publish(dict(self.payload, intent=bot.intent(self.pr), invalidate=True)),
                         "pending")
        self.assertIsNone(self.gate["conclusion"])
        self.assertIsNone(bot.previous(self.pr, self.gate))

    def test_refresh_needs_app_receipt_on_this_pr(self):
        self.assertEqual(self.refresh(), "missing_report")
        self.assertEqual(self.publish(), "confirmed")
        self.gate["external_id"] = self.gate["external_id"].replace("v2:7:", "v2:8:")
        self.assertEqual(self.refresh(), "missing_report")
        self.gate["app"]["id"] = 123
        self.assertEqual(self.refresh(), "missing_report")

    def test_unsigned_or_tampered_report_never_writes(self):
        self.assertEqual(bot.publish(self.event, self.key), "untrusted_dispatch")
        payload = dict(self.payload, signature=bot.signature(self.payload, self.key), base="c" * 40)
        self.assertEqual(bot.publish(dict(self.event, client_payload=payload), self.key), "untrusted_dispatch")
        self.assertIsNone(self.gate)
        self.assertEqual(self.comments, [])

    def test_error_reading_roles_never_writes(self):
        with patch.object(bot, "maintainer", side_effect=[True, OSError()]), self.assertRaises(OSError):
            self.publish()
        self.assertEqual(self.comments, [])


class LazyfillTokenTest(unittest.TestCase):
    @patch.dict(os.environ, {"GH_TOKEN": "read", "LAZYFILL_TOKEN": "publisher"}, clear=True)
    @patch.object(bot.subprocess, "run")
    def test_fixed_write_targets_and_tokens(self, run):
        run.return_value.stdout = "{}"
        bot.api("pulls/7")
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "read"})
        bot.api("issues/7/comments", data={"body": "Example"})
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "publisher"})
        self.assertNotIn("publisher", str(run.call_args.args))
        with self.assertRaises(ValueError):
            bot.api("pulls/7/reviews", data={})
        thread = dict(body="Example", commit_id="a" * 40, path="Test.lean", subject_type="file")
        for bad in (dict(thread, subject_type="line"), dict(thread, in_reply_to=1),
                    dict(thread, commit_id="main"), dict(thread, line=3), {"body": "Example"}):
            with self.assertRaises(ValueError):
                bot.api("pulls/7/comments", data=bad)
        with self.assertRaises(ValueError):
            bot.api("pulls/comments/5", data=thread)
        bot.api("pulls/7/comments", data=thread)
        self.assertIn("POST", run.call_args.args[0])
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "publisher"})
        bot.api("check-runs/11", data={})
        self.assertIn("PATCH", run.call_args.args[0])
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "publisher"})
        bot.api("pulls/7/requested_reviewers", data={"reviewers": [bot.OWNER]})
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "publisher"})
        with self.assertRaises(ValueError):
            bot.api("pulls/7/requested_reviewers", data={"reviewers": ["someone"]})
        self.assertEqual(run.call_count, 5)

    @patch.dict(os.environ, {"GH_TOKEN": "read", "LAZYFILL_TOKEN": "publisher"}, clear=True)
    @patch.object(bot.subprocess, "run")
    def test_gh_error_reports_status_without_response_body(self, run):
        run.side_effect = bot.subprocess.CalledProcessError(
            1, ["gh"], output="private response", stderr="gh: sensitive data (HTTP 403)")
        with patch.object(bot.sys, "stderr", new_callable=StringIO) as stream:
            with self.assertRaises(bot.subprocess.CalledProcessError):
                bot.api("issues/7/comments", data={"body": "private report"})
        self.assertEqual(stream.getvalue(), "GitHub API returned HTTP 403 for issues/7/comments\n")

    @patch.dict(os.environ, {"GH_TOKEN": "read"}, clear=True)
    @patch.object(bot.subprocess, "run")
    def test_no_personal_or_actions_fallback(self, run):
        for path, payload in [("issues/7/comments", {"body": "Example"}),
                              ("pulls/7/comments", dict(body="Example", commit_id="a" * 40,
                                                        path="Test.lean", subject_type="file")),
                              ("pulls/7/requested_reviewers", {"reviewers": [bot.OWNER]}),
                              ("check-runs", {})]:
            with self.assertRaises(ValueError):
                bot.api(path, data=payload)
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
