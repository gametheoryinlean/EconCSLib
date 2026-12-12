"""Exercise the publisher with GitHub-shaped fixtures and no network access."""

from copy import deepcopy
import os
import unittest
from unittest.mock import patch

from scripts import lazyfill as bot


class LazyfillTest(unittest.TestCase):
    def setUp(self):
        self.user = dict(id=1, login="reviewer", type="User")
        self.sender = dict(id=2, login="operator", type="User")
        self.roles = {"reviewer": "maintain", "operator": "admin"}
        self.head = "a" * 40
        self.repo = dict(id=bot.REPO_ID, full_name=bot.REPO)
        self.pr = dict(number=7, state="open", draft=False, title="A theorem", body=None,
                       user=dict(id=3), head=dict(sha=self.head),
                       base=dict(ref="main", repo=self.repo, sha="b" * 40))
        self.current = deepcopy(self.pr)
        self.approval = dict(state="APPROVED", commit_id=self.head, user=self.user)
        self.reviews = [self.approval]
        self.checks = [dict(status="completed", conclusion="success", name=name,
                            head_sha=self.head, app=dict(id=15368))
                       for name in ("build", "build_blueprint")]
        self.comments = []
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
            self.assertEqual(path, "issues/7/comments")
            self.comments.append(dict(user=dict(id=bot.BOT_ID), body=data["body"]))
            return self.comments[-1]
        elif path == "pulls/7":
            self.reads += 1
            return self.pr if self.reads == 1 else self.current
        elif path == "pulls/7/reviews?per_page=100":
            self.assertTrue(pages)
            return self.reviews
        elif path == "issues/7/comments?per_page=100":
            self.assertTrue(pages)
            return self.comments
        elif path == f"commits/{self.head}/check-runs?filter=latest&per_page=100":
            return dict(check_runs=self.checks, total_count=len(self.checks))
        elif path.startswith("collaborators/"):
            login = path.split("/")[1]
            return dict(user=self.sender if login == "operator" else self.user,
                        role_name=self.roles[login], permission="write")
        else:
            self.fail(path)

    def denied(self):
        self.reads = 0
        self.assertNotEqual(bot.publish(self.event), "published")
        self.assertEqual(self.comments, [])

    def test_one_approval_and_idempotent_retry(self):
        self.reviews.append(dict(self.approval, state="COMMENTED"))
        self.assertEqual(bot.publish(self.event), "published")
        self.assertEqual(bot.publish(self.event), "already_published")
        self.assertEqual(len(self.comments), 1)
        self.assertIn("## Lazyfill", self.comments[0]["body"])
        self.assertIn(self.head, self.comments[0]["body"])

    def test_no_stale_author_dismissed_bot_or_changed_opinion(self):
        for reviews in ([], [dict(self.approval, commit_id="c" * 40)],
                        [dict(self.approval, user=dict(self.user, type="Bot"))],
                        [dict(self.approval, user=dict(self.user, id=3))],
                        [self.approval, dict(self.approval, state="DISMISSED")],
                        [self.approval, dict(self.approval, state="CHANGES_REQUESTED")]):
            self.reviews = reviews
            self.denied()

    def test_current_role_of_sender_and_reviewer(self):
        for name in self.roles:
            original = self.roles[name]
            for role in ("read", "triage", "write", "custom"):
                self.roles[name] = role
                self.denied()
            self.roles[name] = original
        self.roles["reviewer"] = "admin"
        self.assertEqual(bot.publish(self.event), "published")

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
        self.comments.append(dict(user=dict(id=4), body=bot.marker(7, self.head) + "\nforged"))
        self.assertEqual(bot.publish(self.event), "published")
        self.assertEqual(len(self.comments), 2)

    def test_incomplete_and_malformed_payloads(self):
        for delta in (dict(results={}), dict(results={"scope": self.results["scope"]}),
                      dict(head="x"), dict(number=True), dict(number="../issues"),
                      dict(results={"other": self.results["scope"]})):
            with patch.dict(self.payload, delta), self.assertRaises(ValueError):
                bot.publish(self.event)
        self.assertEqual(self.comments, [])

    def test_early_block_and_untrusted_text(self):
        item = dict(file="Test.lean", line=5, issue="Gap", fix="Change lemma", evidence="Line 5")
        self.payload["results"] = dict(scope=dict(verdict="block", findings=[item],
            summary="Untrusted\n\n## fake heading\n@someone\r\n```"))
        self.assertEqual(bot.publish(self.event), "published")
        text = self.comments[0]["body"]
        self.assertIn("Remaining rubrics were skipped", text)
        self.assertIn("Test.lean L5", text)
        self.assertNotIn("@someone", text)
        self.assertNotIn("\n## fake", text)

    def test_error_reading_roles_never_writes(self):
        with patch.object(bot, "maintainer", side_effect=[True, OSError()]), self.assertRaises(OSError):
            bot.publish(self.event)
        self.assertEqual(self.comments, [])


class LazyfillTokenTest(unittest.TestCase):
    @patch.dict(os.environ, {"GH_TOKEN": "read", "LAZYFILL_TOKEN": "publisher"}, clear=True)
    @patch.object(bot.subprocess, "run")
    def test_only_comment_creation_uses_the_app_token(self, run):
        run.return_value.stdout = "{}"
        bot.api("pulls/7")
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "read"})
        bot.api("issues/7/comments", data={"body": "Example"})
        self.assertEqual(run.call_args.kwargs["env"], {"GH_TOKEN": "publisher"})
        self.assertNotIn("publisher", str(run.call_args.args))
        with self.assertRaises(ValueError):
            bot.api("pulls/7/reviews", data={})
        self.assertEqual(run.call_count, 2)

    @patch.dict(os.environ, {"GH_TOKEN": "read"}, clear=True)
    @patch.object(bot.subprocess, "run")
    def test_no_personal_or_actions_fallback(self, run):
        with self.assertRaises(ValueError):
            bot.api("issues/7/comments", data={"body": "Example"})
        run.assert_not_called()


if __name__ == "__main__":
    unittest.main()
