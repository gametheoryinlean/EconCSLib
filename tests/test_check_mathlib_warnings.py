"""Regression tests for Lean source policy, warning coverage and failure propagation."""

import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from scripts import check_mathlib_warnings as checks


OPEN = "warning: EconCSLib/OpenProblem/A.lean:5:0: declaration uses `sorry`"


class MathlibWarningsTest(unittest.TestCase):
    def test_warning_kinds_and_cached_replays(self):
        unexpected = {
            "warning: A.lean:5:0: `if_pos` has been deprecated: Use `ite_eq_left` instead",
            "warning: B.lean:2:0: 'Mathlib.Data.Real.Basic' has been deprecated",
            "warning: C.lean: imports a package designed for use with the module system",
            "warning: D.lean:4:1: declaration uses `sorry`",
            "warning: EconCSLib/OpenProblem/E.lean:7:0: This simp argument is unused:",
            "warning: Lake package configuration changed",
            "info: EconCSLib/A.lean:7:0: Try this:",
            OPEN + " and another warning",
            OPEN.replace("/OpenProblem/", "/OpenProblemExtra/"),
        }
        output = "\n".join([*unexpected, *unexpected, f"\x1b[33m{OPEN}\x1b[0m", OPEN])
        self.assertEqual(checks.diagnostics(output), (unexpected, {OPEN}))

    @patch("sys.stderr")
    @patch("sys.stdout")
    @patch.object(checks.subprocess, "run")
    def test_open_warnings_must_match_locations(self, run, stdout, stderr):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "EconCSLib/OpenProblem/A.lean"
            source.parent.mkdir(parents=True)
            source.write_text(
                "-- theorem bogus : answer(sorry) := by sorry\n"
                "theorem solved : True := trivial\n"
                "private theorem openQuestion : answer(sorry) ↔ True := by sorry\n"
            )
            expected = checks.expected_open_warnings(root)
            warning = OPEN.replace(":5:0:", ":3:16:")
            self.assertEqual(expected, {warning})
            for log, code in [(warning, 0), (warning + "\n" + warning, 0), ("", 1),
                              (OPEN, 1), (warning + "\n" + OPEN, 1)]:
                run.return_value = subprocess.CompletedProcess([], 0, log)
                self.assertEqual(checks.run(["lake", "build", "A"], building=True,
                                            expected=expected), code)

    def test_source_policy(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "EconCSLib/OpenProblem/A.lean"
            source.parent.mkdir(parents=True)
            for code in [
                "set_option linter.unusedVariables false",
                "set_option pp.universes true in\nexample : True := trivial",
                "@[nolint docBlame] def x := 0",
                "example : True := by native_decide",
                "public import /- comment -/ Mathlib",
                "import «Mathlib»",
                "import all «Mathlib»",
                "run_cmd Lean.withOptions (fun o => o) (pure ())",
                "run_cmd let _ := Lean.Options.setBool",
                "#guard_msgs in\n#check Nat",
                "axiom bogus : False",
                "unsafe def x := 1",
                "opaque secret : Nat",
                "partial def spin : Nat := spin",
                "@[extern] def foreign := 0",
                "theorem unscoped : False := by sorry",
            ]:
                with self.subTest(code=code):
                    source.write_text(code)
                    self.assertTrue(checks.source_violations(source, root))
            source.write_text(
                'module\npublic import Mathlib.Data.Nat.Basic\n'
                'import «Mathlib».Data.Nat.Defs\n'
                '/- set_option /- nolint -/ native_decide -/\n'
                'def banner := "set_option" -- import Mathlib\n'
                'theorem unsolved : answer(sorry) ↔ True := by sorry\n'
            )
            self.assertEqual(checks.source_violations(source, root), [])
            other = root / "A.lean"
            other.write_text(source.read_text())
            self.assertTrue(checks.source_violations(other, root))

    def test_option_syntax_and_interpolated_expressions(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "Fixture.lean"
            source.write_text(
                'def Auction.Options.setReserve := 1\n'
                'def Simulation.maxHeartbeats := Auction.Options.setReserve\n'
                'def s := s!"set_option {Simulation.maxHeartbeats} \\{native_decide"\n'
                'def t := "literal {set_option maxHeartbeats 0 in 5}"\n'
            )
            self.assertEqual(checks.source_violations(source, root), [])
            for code in [
                's!"value {(set_option pp.universes true in (2 : Nat))}"',
                'm!"{(1 : Nat)} {{ field := (set_option pp.all true in 3) }}"',
                's!"{(by native_decide : True)}"',
                'dbg_trace "{(set_option pp.all true in 3)}"; 4',
                'Lean.Core.withOptionsUnrestricted',
                '_root_.Lean.Options.setBool',
            ]:
                with self.subTest(code=code):
                    source.write_text("module\ndef fixture := " + code)
                    errors = checks.source_violations(source, root)
                    self.assertTrue(errors)
                    self.assertIn("Fixture.lean:2:", errors[0])

    @patch.object(checks, "CODE_LINE_LIMIT", 2)
    def test_code_lines_skip_whitespace_and_comments(self):
        with TemporaryDirectory() as directory:
            source = Path(directory) / "Test.lean"
            code = 'module\n /- a\nb -/\n\n-- text\ndef a := "b"\n'
            source.write_text(code)
            self.assertEqual(checks.source_violations(source, source.parent), [])
            source.write_text(code + "def b := a -- comment")
            self.assertTrue(checks.source_violations(source, source.parent))

    def test_config_rejects_overrides_and_exemptions(self):
        template = (checks.ROOT / "lakefile.toml").read_text()
        with TemporaryDirectory() as directory:
            root = Path(directory)
            config = root / "lakefile.toml"
            config.write_text(template)
            self.assertEqual(checks.configuration_violations(root), [])
            for changed in [
                template.replace('plugins = ["EconCSLibLinters:shared"]', '', 1),
                template.replace('srcDir = "scripts/ci"', 'srcDir = "elsewhere"'),
                template.replace("warningAsError = true", "warningAsError = false"),
                template.replace("mathlibStandardSet = true", "mathlibStandardSet = false"),
                template + "\nmoreLeanArgs = ['-DmaxHeartbeats=0']\n",
                template + "\nleanOptions = { linter.all = false }\n",
            ]:
                config.write_text(changed)
                self.assertTrue(checks.configuration_violations(root))
            config.write_text(template)
            (root / "scripts").mkdir()
            (root / "scripts/nolints-style.txt").write_text("EconCSLib/A.lean")
            self.assertTrue(checks.configuration_violations(root))

    def test_optional_modules_are_included(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            for name in ("Examples/A", "OpenProblem/B"):
                source = root / "EconCSLib" / (name + ".lean")
                source.parent.mkdir(parents=True)
                source.touch()
            self.assertEqual(checks.targets(root), [
                "EconCSLib", "EconCSLib.Examples.A", "EconCSLib.OpenProblem.B",
            ])

    @patch("sys.stderr")
    @patch("sys.stdout")
    @patch.object(checks.subprocess, "run")
    def test_build_result(self, run, stdout, stderr):
        for code, log, expected in [
            (0, "Build completed successfully", 0),
            (0, OPEN, 0),
            (0, "warning: A.lean:5:0: `if_pos` has been deprecated", 1),
            (0, "warning: B.lean:1:0: unexpected lint", 1),
            (2, "error: build failed", 2),
        ]:
            run.return_value = subprocess.CompletedProcess([], code, log)
            self.assertEqual(checks.run(["lake", "build", "A"], building=True), expected)
            stdout.write.assert_any_call(log)

    @patch.object(checks, "targets", return_value=["EconCSLib"])
    @patch.object(checks, "source_violations", return_value=[])
    @patch.object(checks, "lint_declarations", return_value=3)
    @patch.object(checks, "run")
    def test_both_linters_are_required(self, run, lint, sources, targets):
        run.side_effect = [0, 2]
        self.assertEqual(checks.main(), 2)
        self.assertEqual(run.call_args.args[0], ["lake", "exe", "lint-style", "EconCSLib"])
        lint.assert_not_called()
        run.side_effect = [0, 0]
        self.assertEqual(checks.main(), 3)
        lint.assert_called_once_with(["EconCSLib"])
        lint.return_value = 0
        run.side_effect = [0, 0, 4]
        self.assertEqual(checks.main(), 4)
        self.assertIn("scripts/ci/DeclarationAudit.lean", run.call_args.args[0])


class LeanQualityIntegrationTest(unittest.TestCase):
    """Use actual Lean diagnostics, including private declarations and the plugin."""

    @staticmethod
    def lean(*args, env=None):
        return subprocess.run(
            ["lake", "env", "lean", *args], cwd=checks.ROOT, env=env,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
        )

    @staticmethod
    def isolated(directory, *args):
        # Use the pinned compiler with only the fixture directory and Lean's
        # sysroot on the search path, including for the stand-in Mathlib module.
        return subprocess.run(
            ["lean", *args], cwd=checks.ROOT, env=dict(os.environ, LEAN_PATH=directory),
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, timeout=120,
        )

    def test_conflicting_local_declarations_rejected(self):
        with TemporaryDirectory() as directory:
            for module, text in [
                ("Witness", "theorem auditProbe : True := True.intro"),
                ("HiddenAxiom", "axiom auditProbe : True"),
                ("DifferentBody", "theorem auditProbe : True := id True.intro"),
            ]:
                source = Path(directory) / f"{module}.lean"
                source.write_text(text + "\n")
                built = self.isolated(directory, f"--root={directory}", "-o",
                                      source.with_suffix(".olean"), source)
                self.assertEqual(built.returncode, 0, built.stdout)
            for other in ("HiddenAxiom", "DifferentBody"):
                with self.subTest(other=other):
                    result = self.isolated(directory, "-DwarningAsError=true", "--run",
                                           "scripts/ci/DeclarationAudit.lean", "Witness", other)
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("conflicting module-local declaration auditProbe", result.stdout)

    def test_resolved_import_rejected_without_source_scan(self):
        with TemporaryDirectory() as directory:
            for module, text in [
                ("Mathlib", "module\npublic def fixture := 1\n"),
                ("Client", "module\nimport «Mathlib»\nprivate def read := fixture\n"),
            ]:
                source = Path(directory) / f"{module}.lean"
                source.write_text(text)
                built = self.isolated(directory, f"--root={directory}", "-o",
                                      source.with_suffix(".olean"), source)
                self.assertEqual(built.returncode, 0, built.stdout)
            result = self.isolated(directory, "-DwarningAsError=true", "--run",
                                   "scripts/ci/DeclarationAudit.lean", "Client")
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("Client: direct import of Mathlib", result.stdout)

    def test_private_axiom_and_transitive_dependency_rejected(self):
        with TemporaryDirectory() as directory:
            source = Path(directory) / "Bad.lean"
            source.write_text("module\nprivate axiom badAxiom : False\n"
                              "private theorem consequence : False := badAxiom\n")
            built = self.lean(f"--root={directory}", "-o", source.with_suffix(".olean"), source)
            self.assertEqual(built.returncode, 0, built.stdout)
            env = dict(os.environ, LEAN_PATH=directory)
            result = self.lean("-DwarningAsError=true", "--run", "scripts/ci/DeclarationAudit.lean",
                               "Bad", env=env)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("local axiom", result.stdout)
            self.assertIn("consequence depends on", result.stdout)

    def test_open_answer_cannot_inherit_another_placeholder(self):
        build = checks.ROOT / ".lake/build/lib/lean"
        subprocess.run(["lake", "build", "EconCSLib.OpenProblem.Util.Answer"],
                       cwd=checks.ROOT, check=True, timeout=180, stdout=subprocess.PIPE)
        with TemporaryDirectory(prefix="Audit", dir=build / "EconCSLib/OpenProblem") as directory:
            source = Path(directory) / "Answers.lean"
            module = ".".join(source.relative_to(build).with_suffix("").parts)
            for dependency in (False, True):
                text = ("module\nimport EconCSLib.OpenProblem.Util.Answer\n"
                        "private theorem a : False ∧ (answer(sorry) : Nat) = 0 := by sorry\n"
                        "private theorem b : (answer(sorry) : Nat) = 1 := ")
                text += "False.elim a.1\n" if dependency else "by sorry\n"
                source.write_text(text)
                built = self.lean(f"--root={build}", "-o", source.with_suffix(".olean"), source)
                self.assertEqual(built.returncode, 0, built.stdout)
                # Lean reports the name after the private modifier at column 16.
                for line in (3, 4):
                    self.assertIn(f":{line}:16: warning: declaration uses `sorry`", built.stdout)
                result = self.lean("-DwarningAsError=true", "--run",
                                   "scripts/ci/DeclarationAudit.lean", module)
                if dependency:
                    self.assertNotEqual(result.returncode, 0, result.stdout)
                    self.assertIn("b depends on an unresolved declaration via", result.stdout)
                else:
                    self.assertEqual(result.returncode, 0, result.stdout)

    def test_long_proof_boundary(self):
        build = checks.ROOT / ".lake/build/lib"
        subprocess.run(["lake", "build", "EconCSLibLinters:shared"], cwd=checks.ROOT,
                       check=True, timeout=180, stdout=subprocess.PIPE)
        plugins = [p for p in build.glob("*EconCSLibLinters.*")
                   if p.suffix in {".so", ".dylib", ".dll"}]
        self.assertEqual(len(plugins), 1)
        with TemporaryDirectory() as directory:
            source = Path(directory) / "Long.lean"
            for skips in (198, 199):
                source.write_text("module\nexample : True := by\n  /- comment\n  -/\n"
                                  + "  skip\n" * skips + "  trivial\n")
                result = self.lean("-DwarningAsError=true", f"--plugin={plugins[0]}", source)
                if skips == 198:
                    self.assertEqual(result.returncode, 0, result.stdout)
                else:
                    self.assertNotEqual(result.returncode, 0)
                    self.assertIn("201 non-comment lines", result.stdout)


if __name__ == "__main__":
    unittest.main()
