import os
import subprocess
import unittest

from scripts.check_noncomputable import (
    MARKER,
    QueryResult,
    base_payload,
    check,
    count_sections,
    parse_query,
    query,
    relaxations,
    structure_errors,
)

MODULES = ["Lib.Exec", "Lib.Analytic", "Lib.Examples.Game", "Other.Thing"]


def entry(name, reason="A measure built from rational weights.", lemmas=("Lib.bridge",)):
    return {"declaration": name, "reason": reason, "bridge_lemmas": list(lemmas)}


def payload(*entries, executable=("Lib.Exec",), legacy=None, exclude=("Other",)):
    return {
        "schema": 2,
        "scope": {"include": ["Lib"], "exclude": list(exclude), "aggregates": []},
        "executable_modules": list(executable),
        "legacy_noncomputable_sections": dict(legacy or {}),
        "declarations": list(entries),
    }


def result(entries=(), bridges=(), unlisted=None, aggregates=()):
    return QueryResult(dict(unlisted or {}), list(entries), list(bridges), list(aggregates))


def errors_of(data, query_result, sections=None, modules=MODULES):
    assert structure_errors(data) == [], structure_errors(data)
    return check(data, modules, dict(sections or {}), query_result)


class AllowlistCheckTest(unittest.TestCase):
    def assert_error(self, errors, fragment):
        self.assertTrue(any(fragment in e for e in errors), errors)

    def test_accepts_reviewed_and_baseline_entries(self):
        data = payload(entry("Lib.measure"), entry("Lib.old", "baseline", ()))
        found = result([("noncomputable", "Lib.Analytic")] * 2, ["theorem"])
        self.assertEqual(errors_of(data, found), [])

    def test_rejects_unlisted_declaration(self):
        errors = errors_of(payload(), result(unlisted={"Lib.measure": "Lib.Analytic"}))
        self.assert_error(errors, "not in the allowlist")

    def test_rejects_stale_entries(self):
        for status, owner, text in [("computable", "-", "listed but computable"),
                                    ("absent", "-", "listed but absent"),
                                    ("out_of_scope", "Other.Thing", "listed but out of scope")]:
            errors = errors_of(payload(entry("Lib.x")), result([(status, owner)], ["theorem"]))
            self.assert_error(errors, text)

    def test_rejects_missing_or_non_theorem_bridge(self):
        data = payload(entry("Lib.measure"))
        self.assert_error(errors_of(data, result([("noncomputable", "Lib.Analytic")], ["missing"])),
                          "bridge lemma Lib.bridge does not exist")
        self.assert_error(errors_of(data, result([("noncomputable", "Lib.Analytic")],
                                                 ["not_theorem"])),
                          "bridge lemma Lib.bridge is not a theorem")

    def test_rejects_noncomputable_in_executable_module(self):
        errors = errors_of(payload(entry("Lib.run")), result([("noncomputable", "Lib.Exec")],
                                                             ["theorem"]))
        self.assert_error(errors, "executable module Lib.Exec must stay computable")

    def test_rejects_unknown_executable_module(self):
        errors = errors_of(payload(executable=("Lib.Gone",)), result())
        self.assert_error(errors, "listed as executable but not a scoped module")

    def test_section_counts_must_match(self):
        errors = errors_of(payload(), result(), sections={"Lib/New.lean": 1})
        self.assert_error(errors, "1 `noncomputable section` commands, 0 allowed")
        errors = errors_of(payload(legacy={"Lib/Old.lean": 1}), result(),
                           sections={"Lib/Old.lean": 2})
        self.assert_error(errors, "2 `noncomputable section` commands, 1 allowed")
        errors = errors_of(payload(legacy={"Lib/Old.lean": 1}), result())
        self.assert_error(errors, "lower the legacy count")

    def test_requires_every_module_classified(self):
        modules = MODULES + ["New.Example"]
        self.assert_error(errors_of(payload(), result(), modules=modules),
                          "New.Example: not classified")
        data = payload()
        data["scope"]["aggregates"] = ["New.Example"]
        self.assertEqual(errors_of(data, result(aggregates=[0]), modules=modules), [])
        self.assert_error(errors_of(data, result(aggregates=[3]), modules=modules),
                          "an aggregate must own no declaration, found 3")
        data["scope"]["aggregates"] = ["Gone.Module"]
        self.assert_error(errors_of(data, result(aggregates=[0]), modules=modules),
                          "Gone.Module: listed in scope.aggregates but not a library module")


class StructureTest(unittest.TestCase):
    def assert_error(self, data, fragment):
        errors = structure_errors(data)
        self.assertTrue(any(fragment in e for e in errors), errors)

    def test_rejects_bad_entries_without_crashing(self):
        self.assert_error(payload(entry("Lib.m", " ")), "reason must be a nonempty string")
        self.assert_error(payload(entry("Lib.m", lemmas=())), "needs at least one bridge lemma")
        self.assert_error(payload(entry("Lib.m"), entry("Lib.m")), "duplicate entry")
        self.assert_error(payload(dict(entry("Lib.m"), module="Lib")), "fields must be exactly")
        self.assert_error(payload({"declaration": "Lib.m", "reason": "x"}), "fields must be exactly")
        self.assert_error(payload(entry("Lib.m", lemmas=[{}])), "is not a Lean name")
        self.assert_error(payload(entry("Lib.m", lemmas=["Lib.bridge "])), "is not a Lean name")
        self.assert_error(payload(entry("Lib.m", lemmas=["Lib.b", "Lib.b"])), "duplicate items")
        self.assert_error(payload(entry(" Lib.m")), "is not a Lean name")
        self.assert_error(payload(entry("Lib.«odd name»")), "is not a Lean name")
        self.assert_error(payload(entry("_private.Lib.00.m")), "is not a Lean name")
        self.assert_error(payload(entry("Lib.m", lemmas=["Lib.01"])), "is not a Lean name")
        self.assertEqual(structure_errors(payload(entry("_private.Lib.0.m", lemmas=["Lib.b10"]))), [])

    def test_rejects_bad_configuration(self):
        data = payload()
        data["legacy_noncomputable_sections"] = {"Lib/Old.lean": 0}
        self.assert_error(data, "positive counts")
        data = payload()
        data["scope"]["include"] = "Lib"
        self.assert_error(data, "scope.include: must be a list")
        data = payload()
        data["extra"] = 1
        self.assert_error(data, "fields must be exactly")
        data = payload()
        data["schema"] = 1
        self.assert_error(data, "schema must be 2")


class RelaxationTest(unittest.TestCase):
    def test_policy_can_only_tighten(self):
        old = entry("Lib.old", "baseline", ())
        base = payload(old, legacy={"Lib/A.lean": 1})
        self.assertEqual(relaxations(payload(old, legacy={"Lib/A.lean": 1}), base), [])
        self.assertEqual(relaxations(payload(), base), [])
        cases = [
            (payload(old, entry("Lib.new", "baseline", ()), legacy={"Lib/A.lean": 1}),
             "Lib.new: new baseline entry"),
            (payload(old, legacy={"Lib/A.lean": 2}), "count grew to 2"),
            (payload(old, legacy={"Lib/A.lean": 1, "Lib/B.lean": 1}), "Lib/B.lean"),
            (payload(old, executable=(), legacy={"Lib/A.lean": 1}),
             "Lib.Exec: removed from executable_modules"),
            (payload(old, exclude=("Other", "Lib.Analytic"), legacy={"Lib/A.lean": 1}),
             "Lib.Analytic: added to scope.exclude"),
        ]
        for current, fragment in cases:
            found = relaxations(current, base)
            self.assertTrue(any(fragment in x for x in found), (fragment, found))
        narrower = payload(old, legacy={"Lib/A.lean": 1})
        narrower["scope"]["include"] = []
        self.assertIn("Lib: removed from scope.include", relaxations(narrower, base))


class SectionScanTest(unittest.TestCase):
    def test_counts_commands_only(self):
        self.assertEqual(count_sections("open Foo\n\nnoncomputable section\n"), 1)
        self.assertEqual(count_sections("/- Analytic. -/ noncomputable section\n"), 1)
        self.assertEqual(count_sections("noncomputable section\nend\nnoncomputable section X\n"), 2)
        self.assertEqual(count_sections("/-\nnoncomputable section\nis avoided here.\n-/\n"), 0)
        self.assertEqual(count_sections("/- outer /- inner -/ noncomputable section -/\n"), 0)
        self.assertEqual(count_sections("-- noncomputable section\n"), 0)
        self.assertEqual(count_sections('def s := "noncomputable section"\n'), 0)
        self.assertEqual(count_sections('def c := \'"\'\nnoncomputable section\n'), 1)
        self.assertEqual(count_sections("theorem f' : True := trivial\nnoncomputable section\n"), 1)
        self.assertEqual(count_sections("noncomputable def f := 0\n"), 0)
        self.assertEqual(count_sections("my_noncomputable section\n"), 0)
        self.assertEqual(count_sections('def t := r#"a"b"#\n\nnoncomputable section\n'), 1)
        self.assertEqual(count_sections('def t := r"noncomputable section"\n'), 0)
        self.assertEqual(count_sections("def «noncomputable section» : Nat := 0\n"), 0)
        self.assertEqual(count_sections("def bar := 0\nnoncomputable section\n"), 1)


class QueryOutputTest(unittest.TestCase):
    def lines(self, *records):
        return "\n".join(MARKER + "\t" + "\t".join(r) for r in records)

    def test_parses_complete_output(self):
        output = "noise\n" + self.lines(("unlisted", "Lib.A", "Lib.f"),
                                        ("entry", "0", "noncomputable", "Lib.A"),
                                        ("bridge", "0", "theorem"), ("aggregate", "0", "0"),
                                        ("done", "1", "1", "1", "1"))
        parsed = parse_query(output + "\ntrailing diagnostics", 1, 1, 1)
        self.assertEqual(parsed.aggregates, [0])
        self.assertEqual(parsed.unlisted, {"Lib.f": "Lib.A"})
        self.assertEqual(parsed.entries, [("noncomputable", "Lib.A")])
        self.assertEqual(parsed.bridges, ["theorem"])

    def test_rejects_malformed_or_incomplete_output(self):
        bad = [
            [("entry", "0", "noncomputable"), ("done", "1", "0", "0", "0")],
            [("entry", "0", "noncomputable", "Lib.A")],
            [("done", "1", "0", "0", "0")],
            [("bridge", "1", "theorem"), ("done", "0", "1", "0", "0")],
            [("done", "1", "0", "0", "0"), ("entry", "0", "noncomputable", "Lib.A")],
        ]
        for records in bad:
            with self.assertRaises(ValueError):
                parse_query(self.lines(*records), 1 if records[0][0] != "bridge" else 0,
                            1 if records[0][0] == "bridge" else 0)


class BaseRevisionTest(unittest.TestCase):
    def runner(self, responses):
        def run(command):
            for prefix, code, stdout in responses:
                if command[: len(prefix)] == prefix:
                    return subprocess.CompletedProcess(command, code, stdout)
            raise AssertionError(command)
        return run

    def test_unresolvable_revision_fails(self):
        run = self.runner([(["git", "rev-parse"], 1, "")])
        with self.assertRaises(SystemExit):
            base_payload("nope", run)

    def test_absent_allowlist_is_initial_adoption(self):
        run = self.runner([(["git", "rev-parse"], 0, "abc\n"), (["git", "ls-tree"], 0, "")])
        self.assertIsNone(base_payload("main", run))

    def test_read_failures_fail_closed(self):
        listed = [(["git", "rev-parse"], 0, "abc\n"),
                  (["git", "ls-tree"], 0, "scripts/noncomputable_allowlist.json\n")]
        for tail in ([(["git", "show"], 128, "")], [(["git", "show"], 0, "{oops")],
                     [(["git", "show"], 0, "{}")]):
            with self.assertRaises(SystemExit):
                base_payload("main", self.runner(listed + tail))
        with self.assertRaises(SystemExit):
            base_payload("main", self.runner([(["git", "rev-parse"], 0, "abc\n"),
                                              (["git", "ls-tree"], 128, "")]))

    def test_reads_well_formed_allowlist(self):
        import json
        run = self.runner([(["git", "rev-parse"], 0, "abc\n"),
                           (["git", "ls-tree"], 0, "scripts/noncomputable_allowlist.json\n"),
                           (["git", "show"], 0, json.dumps(payload()))])
        self.assertEqual(base_payload("main", run), payload())


@unittest.skipUnless(os.environ.get("NONCOMPUTABLE_LEAN_TESTS"),
                     "set NONCOMPUTABLE_LEAN_TESTS=1 after building the library")
class LeanQueryTest(unittest.TestCase):
    def test_environment_query(self):
        module = "EconCSLib.Math.FixedPoint.Brouwer"
        found = query([module], ["Fcolor", "Nat.add", "Lib.absent"],
                      ["Nat.succ", "Nat.add_comm", "Lib.absent"], build=False,
                      aggregates=["EconCSLib.Math.Simplex"])
        self.assertGreater(found.aggregates[0], 0)
        # `Fcolor` is noncomputable only through its enclosing section.
        self.assertEqual(found.entries[0], ("noncomputable", module))
        self.assertEqual(found.entries[1][0], "computable")
        self.assertEqual(found.entries[2][0], "absent")
        self.assertEqual(found.bridges, ["not_theorem", "theorem", "missing"])
        self.assertNotIn("Fcolor", found.unlisted)
        self.assertIn("room_seq", found.unlisted)
        self.assertTrue(all(owner == module for owner in found.unlisted.values()))


if __name__ == "__main__":
    unittest.main()
