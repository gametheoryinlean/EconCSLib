import unittest

from scripts.check_noncomputable import SECTION_RE, check

MODULES = ["Lib.Exec", "Lib.Analytic"]


def entry(name, reason="A measure built from rational weights.", lemmas=("Lib.bridge",)):
    return {"declaration": name, "reason": reason, "bridge_lemmas": list(lemmas)}


def payload(*entries, executable=("Lib.Exec",), legacy=()):
    return {
        "schema": 1,
        "scope": {"include": ["Lib"]},
        "executable_modules": list(executable),
        "legacy_noncomputable_sections": list(legacy),
        "declarations": list(entries),
    }


class NoncomputableAllowlistTest(unittest.TestCase):
    def run_check(self, data, owners, missing=(), sections=(), base=None):
        return check(data, MODULES, set(sections), dict(owners), set(missing), base)

    def assert_error(self, errors, fragment):
        self.assertTrue(any(fragment in e for e in errors), errors)

    def test_accepts_reviewed_and_baseline_entries(self):
        data = payload(entry("Lib.measure"), entry("Lib.old", "baseline", ()))
        owners = {"Lib.measure": "Lib.Analytic", "Lib.old": "Lib.Analytic"}
        self.assertEqual(self.run_check(data, owners), [])

    def test_rejects_unlisted_declaration(self):
        errors = self.run_check(payload(), {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "not in the allowlist")

    def test_rejects_stale_entry(self):
        errors = self.run_check(payload(entry("Lib.nowComputable")), {})
        self.assert_error(errors, "listed but not a noncomputable declaration")

    def test_rejects_empty_reason(self):
        errors = self.run_check(payload(entry("Lib.measure", " ")), {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "reason must be a nonempty string")

    def test_rejects_reviewed_entry_without_bridge(self):
        errors = self.run_check(payload(entry("Lib.measure", lemmas=())),
                                {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "needs at least one bridge lemma")

    def test_rejects_missing_bridge_lemma(self):
        errors = self.run_check(payload(entry("Lib.measure")), {"Lib.measure": "Lib.Analytic"},
                                missing={"Lib.bridge"})
        self.assert_error(errors, "bridge lemma Lib.bridge does not exist")

    def test_rejects_extra_or_missing_fields(self):
        extra = dict(entry("Lib.measure"), module="Lib.Analytic")
        errors = self.run_check(payload(extra), {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "fields must be exactly")
        missing = {"declaration": "Lib.measure", "reason": "x"}
        errors = self.run_check(payload(missing), {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "fields must be exactly")

    def test_rejects_duplicate_entry(self):
        errors = self.run_check(payload(entry("Lib.measure"), entry("Lib.measure")),
                                {"Lib.measure": "Lib.Analytic"})
        self.assert_error(errors, "duplicate entry")

    def test_rejects_noncomputable_in_executable_module(self):
        errors = self.run_check(payload(entry("Lib.run")), {"Lib.run": "Lib.Exec"})
        self.assert_error(errors, "executable module Lib.Exec must stay computable")

    def test_rejects_unknown_executable_module(self):
        errors = self.run_check(payload(executable=("Lib.Gone",)), {})
        self.assert_error(errors, "listed as executable but not a scoped module")

    def test_rejects_new_and_stale_noncomputable_sections(self):
        errors = self.run_check(payload(), {}, sections={"Lib/New.lean"})
        self.assert_error(errors, "new `noncomputable section`")
        errors = self.run_check(payload(legacy=("Lib/Old.lean",)), {})
        self.assert_error(errors, "no longer uses `noncomputable section`")

    def test_baseline_only_shrinks(self):
        old = entry("Lib.old", "baseline", ())
        new = entry("Lib.new", "baseline", ())
        owners = {"Lib.old": "Lib.Analytic", "Lib.new": "Lib.Analytic"}
        errors = self.run_check(payload(old, new), owners, base=payload(old))
        self.assert_error(errors, "Lib.new: new baseline entry")
        self.assertEqual(self.run_check(payload(), {}, base=payload(old)), [])

    def test_section_pattern(self):
        self.assertIsNotNone(SECTION_RE.search("open Foo\n\nnoncomputable section\n"))
        self.assertIsNone(SECTION_RE.search("-- avoid noncomputable section here\n"))
        self.assertIsNone(SECTION_RE.search("noncomputable def f := 0\n"))


if __name__ == "__main__":
    unittest.main()
