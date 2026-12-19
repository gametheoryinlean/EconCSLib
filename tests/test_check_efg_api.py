"""Exercise the real Lean audit against isolated modules of bad declarations."""

import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from scripts import check_efg_api as audit


class DriverTests(unittest.TestCase):
    def test_discovers_new_modules_but_not_similar_names(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            library = root / "EconCSLib/GameTheory"
            (library / "ExtensiveGame").mkdir(parents=True)
            (library / "ExtensiveGame/Future.lean").touch()
            (library / "ExtensiveGameExtra.lean").touch()
            self.assertEqual(audit.modules(root), ["EconCSLib.GameTheory.ExtensiveGame.Future"])

    def test_complete_records_and_summary_required(self):
        record = 'EFG_API\tf\t{"owner":"M"}\n'
        summary = "EFG_OK\t1\t1\t1\n"
        self.assertEqual(audit.parse(record + summary, ["M"], ["f"]), {"f": {"owner": "M"}})
        for bad in ("", record, summary, record * 2 + summary, record + summary * 2,
                    record + "EFG_OK\t1\t0\t1", record.replace('"M"', '"N"') + summary):
            with self.subTest(output=bad), self.assertRaises(ValueError):
                audit.parse(bad, ["M"], ["f"])

    def test_isolated_solver_must_match_combined_record(self):
        solver = "FiniteMarkovChain.Chain.solve"
        with (
            patch("sys.argv", ["check_efg_api.py", "--refresh"]),
            patch("sys.stderr"),
            patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0)),
            patch.object(audit, "run_query", side_effect=[
                {solver: {"type": "A"}}, {solver: {"type": "B"}}]),
            patch.object(Path, "write_text") as write,
        ):
            self.assertEqual(audit.main(), 1)
            write.assert_not_called()


class LeanAuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        folder = tempfile.TemporaryDirectory()
        cls.addClassCleanup(folder.cleanup)
        root = Path(folder.name)
        cls.env = dict(os.environ, LEAN_PATH=str(root))

        # Compile real oleans under the repository's pinned toolchain. Neither
        # the library sources nor the Lake cache is changed by these tests.
        fixtures = {
            "FixtureA": """
noncomputable def badData : Nat := Classical.choice (inferInstance : Nonempty Nat)
unsafe def badUnsafe : Nat := 1
axiom badAxiom : False
theorem indirectAxiom : False := badAxiom
partial def badPartial (n : Nat) : Nat := badPartial n
def publicFn (x : Nat) := x
def changedFn (x : String) := x
def hiddenFn {x : Nat} := x
def renamedFn (x : Nat) := x
def namedArg (y : Nat) := y
def poly.{u} (α : Type u) (a : α) := a
def mono (α : Type) (a : α) := a
inductive T where | mk
instance (priority := 220) instT : Inhabited T := ⟨T.mk⟩
def withInstance [Inhabited Nat] := (0 : Nat)
def withoutInstance (_ : Inhabited Nat) := (0 : Nat)
@[simp] theorem tagged (x : Nat) : publicFn x = x := rfl
theorem untagged (x : Nat) : publicFn x = x := rfl
""",
            "FixtureB": """import FixtureA
def movedFn (x : Nat) := x
""",
            "Witness": "theorem auditProbe : True := True.intro\n",
            "External": "theorem auditProbe : True := True.intro\n",
            "HiddenAxiom": "axiom auditProbe : True\n",
            "ChangedProof": "theorem auditProbe : True := id True.intro\n",
            "Client": "import Witness\ndef clientValue : Nat := 7\n",
            "Facade": "import Client\n",
            "Implementation": """
def wrongAnswer (x : Nat) := x + 1
@[implemented_by wrongAnswer] def identityFn (x : Nat) := x
""",
            "EconCSLib.Math.Probability.FiniteMarkovChain.Helper":
                "theorem auditProbe : True := True.intro\n",
            "EconCSLib.Math.Probability.FiniteMarkovChain":
                "import EconCSLib.Math.Probability.FiniteMarkovChain.Helper\n"
                "def chainValue : Nat := 7\n",
            "EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.Morphism":
                "def mockRelation : Nat := 7\n",
            "IndirectRelation":
                "import EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.Morphism\n",
            "EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite":
                "import IndirectRelation\n",
        }
        for module, source in fixtures.items():
            path = root.joinpath(*module.split(".")).with_suffix(".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source, encoding="utf-8")
            result = subprocess.run(
                ["lean", "-R", str(root), "-o", str(path.with_suffix(".olean")), str(path)],
                cwd=audit.ROOT, env=cls.env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise AssertionError(result.stdout)

        query = "import FixtureB\n" + audit.DRIVER.read_text(encoding="utf-8") + """
run_cmd EfgAudit.checkOwners {} [`EconCSLib.Math.Probability.FiniteLaw.Measure]
run_cmd EfgAudit.checkBoundary `FixtureB [`FixtureA]
run_cmd do
  EfgAudit.checkDeclaration `EconCSLib.Math.Probability.FiniteLaw.Core (← getConstInfo `badData)
run_cmd do EfgAudit.checkDeclaration `FixtureA (← getConstInfo `badUnsafe)
run_cmd do EfgAudit.checkDeclaration `FixtureA (← getConstInfo `indirectAxiom)
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `FixtureA | throwError "fixture missing"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    if (`badPartial).isPrefixOf n then
      EfgAudit.checkDeclaration `FixtureA (← getConstInfo n)
run_cmd do discard <| EfgAudit.signature `deletedFn
run_cmd do
  for name in [`publicFn, `changedFn, `hiddenFn, `renamedFn, `movedFn, `tagged, `untagged,
      `withInstance, `withoutInstance, `poly, `mono, `namedArg, `instT] do
    let sig ← EfgAudit.signature name
    liftIO <| IO.println s!"RECORD\\t{name}\\t{sig.compress}"
"""
        result = subprocess.run(["lean", "--stdin"], input=query, cwd=audit.ROOT, env=cls.env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        cls.log = result.stdout
        if not result.returncode:
            raise AssertionError("Lean silently accepted the negative fixtures")
        cls.records = {}
        for line in cls.log.splitlines():
            if line.startswith("RECORD\t"):
                _, name, data = line.split("\t")
                cls.records[name] = json.loads(data)

    def test_rejections(self):
        for diagnostic in (
                "No declarations audited for EconCSLib.Math.Probability.FiniteLaw.Measure",
                "FixtureB imports FixtureA", "Noncomputable finite-law declaration: badData",
                "Unsafe or partial declaration: badUnsafe",
                "Forbidden axiom dependency: indirectAxiom uses badAxiom",
                "Unsafe or partial declaration: badPartial._unsafe_rec",
                "Missing API declaration deletedFn"):
            with self.subTest(diagnostic=diagnostic):
                self.assertIn(diagnostic, [s.split("error: ", 1)[-1] for s in self.log.splitlines()])
        self.assertEqual(self.log.count("error:"), 7, self.log)

    def test_contract_differences(self):
        records = self.records
        self.assertEqual(len(records), 13, self.log)
        expected = records["publicFn"]
        self.assertEqual(expected, records["renamedFn"])
        self.assertNotEqual(audit.snapshot({"publicFn": expected}),
                            audit.snapshot({"renamedFn": records["renamedFn"]}))
        self.assertNotEqual(expected["owner"], records["movedFn"]["owner"])
        self.assertNotEqual(expected["type"], records["changedFn"]["type"])
        self.assertNotEqual(expected["type"], records["hiddenFn"]["type"])
        self.assertIn("[inst]", records["withInstance"]["type"])
        self.assertNotEqual(records["withInstance"]["type"], records["withoutInstance"]["type"])
        self.assertNotEqual(expected["type"], records["namedArg"]["type"])
        self.assertNotEqual(records["poly"]["universes"], records["mono"]["universes"])
        self.assertIn("instance 220", records["instT"]["attributes"])
        self.assertTrue(records["tagged"]["attributes"])
        self.assertFalse(records["untagged"]["attributes"])

    def run_audit(self, imports, body, diagnostic=None):
        source = "".join(f"import {m}\n" for m in imports) + audit.DRIVER.read_text() + body
        result = subprocess.run(["lean", "--stdin"], input=source, cwd=audit.ROOT, env=self.env,
                                text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if diagnostic is None:
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("EFG_OK\t", result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            errors = [line.split("error: ", 1)[-1] for line in result.stdout.splitlines()
                      if "error:" in line]
            self.assertEqual(errors, [diagnostic], result.stdout)

    def test_transitive_boundary_and_full_replay(self):
        self.run_audit(["Facade"], """
run_cmd do
  EfgAudit.checkBoundary `Facade [] [`Witness]
  EfgAudit.audit [`Facade, `Client, `Witness] [`Client, `Witness] [`clientValue] (strict := true)
""")
        self.run_audit(["Facade"], "\nrun_cmd EfgAudit.checkBoundary `Facade [`Witness]\n",
                       "Facade imports Witness")
        self.run_audit(["Facade", "External"],
                       "\nrun_cmd EfgAudit.checkBoundary `Facade [] [`External]\n",
                       "Facade no longer imports External")

    def test_module_local_duplicates(self):
        for module, error in [
                ("HiddenAxiom", "Axiom declaration: HiddenAxiom defines auditProbe"),
                ("ChangedProof", "Conflicting module-local declaration: auditProbe")]:
            with self.subTest(module=module):
                self.run_audit(["Witness", module],
                               f"\nrun_cmd EfgAudit.audit [`Witness, `{module}] [] []\n", error)

    def test_ordinary_implemented_by_rejected(self):
        self.run_audit(["Implementation"],
                       "\nrun_cmd EfgAudit.audit [`Implementation] [`Implementation] []\n",
                       "Unreviewed implemented_by mapping: identityFn uses wrongAnswer")

    def test_finite_facade_cannot_import_discrete_relations(self):
        root = "EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite"
        self.run_audit([root], "\nrun_cmd EfgAudit.checkFiniteExecutionBoundary\n",
                       f"{root} imports EconCSLib.GameTheory.ExtensiveGame.Relations.Discrete.Morphism")

    def test_strict_replay_includes_nested_chain_modules(self):
        self.run_audit(["EconCSLib.Math.Probability.FiniteMarkovChain", "External"], """
run_cmd do
  let owners := EfgAudit.finiteChainModules (← getEnv)
  EfgAudit.audit owners [`EconCSLib.Math.Probability.FiniteMarkovChain] [] (strict := true)
""", "Replay base already contains auditProbe")

    def test_replay_collisions(self):
        query = "\nrun_cmd EfgAudit.audit [`Witness] [`Witness] [`auditProbe]"
        self.run_audit(["Witness", "External"], query + "\n")
        self.run_audit(["Witness", "External"], query + " (strict := true)\n",
                       "Replay base already contains auditProbe")
        # The merged environment stores Witness's proof but credits ChangedProof
        # as its owner. Omit the owner witness here to exercise the replay check.
        self.run_audit(["ChangedProof", "Witness"],
                       "\nrun_cmd EfgAudit.audit [`Witness] [] []\n",
                       "Conflicting replay declaration: auditProbe")
        self.run_audit(["Client"], query + "\n", "Replay base already imports Witness")
