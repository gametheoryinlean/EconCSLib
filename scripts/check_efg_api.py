#!/usr/bin/env python3
"""Build EFG modules, replay their declarations and check selected public signatures.

The Lean driver consumes the current compiled module graph, independent of the
documentation's lifecycle labels. Ordinary checks are read-only. To opt another
public name into the contract, add it with an empty object to efg_api.json,
run this script with --refresh, and review the diff.
"""

from __future__ import annotations

import argparse
import difflib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DRIVER = ROOT / "scripts/EfgAudit.lean"
CONTRACT = ROOT / "scripts/efg_api.json"

PREFIXES = (
    "GameTheory.ExtensiveGame", "GameTheory.GameForm",
    "Math.Probability", "Math.DependentFiber",
    "Examples.ExtensiveGame", "Examples.FiniteLaw", "Examples.FiniteMarkovChain",
    "Examples.GameForm",
)

# These are implementation witnesses, not a second list of build targets.
# In particular, a deleted file or an implementation reduced to imports must fail.
REQUIRED = """
Math.Probability.FiniteLaw.Core
Math.Probability.FiniteLaw.Product
Math.Probability.FiniteLaw.Conditioning
Math.Probability.FiniteLaw.Coupling
Math.Probability.FiniteLaw.DeferredSampling
Math.Probability.FiniteLaw.Measure
Math.Probability.FiniteMarkovChain
Math.Probability.FiniteMarkovChain.Semantics
Examples.FiniteMarkovChain
Examples.ExtensiveGame.FiniteMarkovChain
Examples.ExtensiveGame.FiniteMarkovChainSemantics
Examples.GameForm
Examples.GameForm.LimitBoundary
GameTheory.GameForm.Basic
GameTheory.GameForm.Strategic
GameTheory.GameForm.Law
GameTheory.GameForm.Distribution
GameTheory.GameForm.Continuation.Core
GameTheory.GameForm.Continuation.Iso
GameTheory.GameForm.Continuation.Simulation
GameTheory.GameForm.IndexedContinuation
GameTheory.GameForm.LimitNash
Math.Probability.Effective.Core
Math.Probability.Effective.Enclosure
Math.Probability.Effective.Semantics
Math.Probability.Effective.Uniform
Math.Probability.Effective.UniformSemantics
Math.Probability.RationalIntervalUnion
Math.Probability.RationalIntervalUnion.Volume
GameTheory.ExtensiveGame.Execution.StoppedExecution
GameTheory.ExtensiveGame.Execution.StochasticExecution
GameTheory.ExtensiveGame.Execution.Truncation
""".split()


def modules(root: Path) -> list[str]:
    """Discover new implementation, facade and example modules automatically."""
    names = (".".join(p.relative_to(root).with_suffix("").parts)
             for p in (root / "EconCSLib").rglob("*.lean"))
    return sorted(name for name in names if any(
        name == "EconCSLib." + prefix or name.startswith("EconCSLib." + prefix + ".")
        for prefix in PREFIXES))


def name_list(names: list[str]) -> str:
    """Lean name literals, encoded as string data rather than generated commands."""
    return "[" + ",\n".join(json.dumps(n, ensure_ascii=False) + ".toName" for n in names) + "]"


# Keep the finite-chain audit in its original import environment as well as
# in the combined run. Other Mathlib imports can recreate Rat.castHom.congr_simp.
CHAIN_ROOTS = [
    "EconCSLib.Examples.FiniteMarkovChain",
    "EconCSLib.Examples.ExtensiveGame.FiniteMarkovChainSemantics",
]
CHAIN_REQUIRED = ["EconCSLib." + n for n in REQUIRED if "FiniteMarkovChain" in n]


def chain_source() -> str:
    imports = "".join(f"import {module}\n" for module in CHAIN_ROOTS)
    required = name_list(CHAIN_REQUIRED)
    return imports + DRIVER.read_text(encoding="utf-8") + f"""
run_cmd do
  let owners := EfgAudit.finiteChainModules (← getEnv)
  liftIO <| IO.println s!"EFG_CHAIN\\t{{(toJson (owners.map toString)).compress}}"
  EfgAudit.audit owners {required} [`FiniteMarkovChain.Chain.solve] (strict := true)
"""


def source(targets: list[str], names: list[str]) -> str:
    imports = "".join(f"import {module}\n" for module in targets)
    required = ["EconCSLib." + n for n in REQUIRED]
    game_form = [m for m in required if m.startswith("EconCSLib.GameTheory.GameForm.")
                 and not m.endswith(".LimitNash")]
    finite_law = [m for m in required if m.startswith("EconCSLib.Math.Probability.FiniteLaw.")
                  and not m.endswith(".Measure")]
    effective = [m for m in required if m.startswith(("EconCSLib.Math.Probability.Effective.",
                                                     "EconCSLib.Math.Probability.RationalIntervalUnion"))]
    return imports + DRIVER.read_text(encoding="utf-8") + f"""
run_cmd do
  EfgAudit.checkBoundary `EconCSLib.GameTheory.GameForm [] {name_list(game_form)}
  EfgAudit.checkBoundary `EconCSLib.Math.Probability.FiniteLaw [] {name_list(finite_law)}
  EfgAudit.checkBoundary `EconCSLib.Math.Probability.Effective.Analytic [] {name_list(effective)}
  EfgAudit.checkBoundary `EconCSLib.Math.Probability.FiniteMarkovChain
    [`Mathlib.MeasureTheory, `EconCSLib.Examples, `EconCSLib.Math.Probability.FiniteMarkovChain.Semantics]
  EfgAudit.checkBoundary `EconCSLib.GameTheory.GameForm.Basic
    [`EconCSLib.GameTheory.StrategicGame]
  EfgAudit.checkFiniteExecutionBoundary
  EfgAudit.checkBoundary `EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Infinite
    [`EconCSLib.GameTheory.ExtensiveGame.Simulation, `EconCSLib.Examples, `EconCSLib.OpenProblem]
    [`EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Finite,
     `EconCSLib.GameTheory.ExtensiveGame.Execution.InfiniteTrajectory,
     `EconCSLib.GameTheory.ExtensiveGame.Observed.Controlled.Law.DiscretePath,
     `EconCSLib.GameTheory.ExtensiveGame.Observed.InfiniteExecution]
  EfgAudit.checkBoundary `EconCSLib.GameTheory.ExtensiveGame.Interface.Winning.Stochastic
    [`EconCSLib.GameTheory.ExtensiveGame.Simulation, `EconCSLib.Examples, `EconCSLib.OpenProblem]
    [`EconCSLib.GameTheory.ExtensiveGame.Interface.Execution.Infinite,
     `EconCSLib.GameTheory.ExtensiveGame.Interface.Winning,
     `EconCSLib.GameTheory.ExtensiveGame.Winning.Chance]
  EfgAudit.audit {name_list(targets)} {name_list(required)} {name_list(names)}
"""


def parse(output: str, targets: list[str], names: list[str]) -> dict:
    records = {}
    summary = []
    for line in output.splitlines():
        if line.startswith("EFG_API\t"):
            _, name, data = line.split("\t", 2)
            if name in records:
                raise ValueError(f"duplicate signature for {name}")
            records[name] = json.loads(data)
            if records[name]["owner"] not in targets:
                raise ValueError(f"{name} is outside the audited modules")
        elif line.startswith("EFG_OK\t"):
            summary.append([int(n) for n in line.split("\t")[1:]])
        else:
            print(line)
    if not names or sorted(records) != sorted(names):
        raise ValueError("incomplete API records")
    if len(summary) != 1 or len(summary[0]) != 3:
        raise ValueError("missing or malformed Lean audit summary")
    nmodules, ndecls, nsignatures = summary[0]
    if nmodules != len(targets) or ndecls <= 0 or nsignatures != len(names):
        raise ValueError("inconsistent Lean audit counts")
    print(f"Audited {ndecls} declarations in {nmodules} modules and {nsignatures} contracts.")
    return records


def snapshot(records: dict) -> str:
    return json.dumps(records, sort_keys=True, ensure_ascii=False, indent=2) + "\n"


def run_query(query: str, targets: list[str], names: list[str], *, chain: bool = False) -> dict:
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT, text=True, input=query,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(1)
    lines = result.stdout.splitlines()
    if chain:
        # Check the dynamic owner count too. Every original witness remains mandatory.
        reports = [json.loads(s.split("\t", 1)[1]) for s in lines if s.startswith("EFG_CHAIN\t")]
        if len(reports) != 1 or not isinstance(reports[0], list):
            raise ValueError("missing or malformed strict chain module list")
        owners = reports[0]
        if len(set(owners)) != len(owners) or not set(targets).issubset(owners):
            raise ValueError("incomplete strict chain module list")
        targets = owners
        lines = [s for s in lines if not s.startswith("EFG_CHAIN\t")]
    return parse("\n".join(lines), targets, names)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true",
                        help="rewrite selected contracts after an intentional API change")
    args = parser.parse_args()
    targets = modules(ROOT)
    expected = CONTRACT.read_text(encoding="utf-8")
    names = sorted(json.loads(expected))
    result = subprocess.run(["lake", "build", *targets], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(result.stdout)
        return 1
    solver = "FiniteMarkovChain.Chain.solve"
    isolated = run_query(chain_source(), CHAIN_REQUIRED, [solver], chain=True)
    combined = run_query(source(targets, names), targets, names)
    if isolated[solver] != combined.get(solver):
        sys.stderr.write(f"{solver} differs between the isolated and combined audits\n")
        return 1
    actual = snapshot(combined)
    if args.refresh:
        CONTRACT.write_text(actual, encoding="utf-8")
    elif expected != actual:
        sys.stderr.writelines(difflib.unified_diff(
            expected.splitlines(True), actual.splitlines(True),
            fromfile="scripts/efg_api.json", tofile="elaborated signatures"))
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
