#!/usr/bin/env python3
"""Check noncomputable declarations against the reviewed allowlist.

The allowlist ``scripts/noncomputable_allowlist.json`` covers the modules
selected by its ``scope``. Every noncomputable declaration owned by a scoped
module needs exactly one entry, and every entry must name a declaration that
is currently noncomputable. An entry has three fields:

* ``declaration``: the full Lean name;
* ``reason``: why the declaration cannot be computable and which computable
  data it is built from;
* ``bridge_lemmas``: theorems tying it to the computable layer. Each name
  must exist in the Lean environment.

Entries whose reason is ``"baseline"`` record declarations that predate the
rule. They may omit bridge lemmas, and with ``--base-ref`` the checker rejects
baseline entries that the base revision did not have, so the baseline only
shrinks. Modules listed in ``executable_modules`` may own no noncomputable
declaration at all. New files do not use ``noncomputable section``; the files
that still do are listed in ``legacy_noncomputable_sections``.

Declarations are found with ``Lean.isNoncomputable`` on the elaborated
environment, so declarations made noncomputable by an enclosing section are
seen as well.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWLIST = Path("scripts/noncomputable_allowlist.json")
SCHEMA_VERSION = 1
ENTRY_FIELDS = {"declaration", "reason", "bridge_lemmas"}
BASELINE_REASON = "baseline"
NONCOMPUTABLE_MARKER = "__NONCOMPUTABLE__"
MISSING_MARKER = "__MISSING_CONSTANT__"
SECTION_RE = re.compile(r"^\s*noncomputable\s+section\b", re.MULTILINE)


def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def has_prefix(module: str, prefix: str) -> bool:
    return module == prefix or module.startswith(prefix + ".")


def scoped_paths(scope: dict) -> list[Path]:
    """Return the Lean sources whose modules the scope selects."""

    paths = []
    for path in sorted((ROOT / "EconCSLib").rglob("*.lean")):
        module = module_name(path)
        if any(has_prefix(module, p) for p in scope["include"]) and not any(
            has_prefix(module, p) for p in scope.get("exclude", [])
        ):
            paths.append(path)
    return paths


def run(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        command, cwd=ROOT, check=False, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )


def render_query(modules: list[str], constants: list[str]) -> str:
    """Lean source printing scoped noncomputable declarations and missing names."""

    imports = "\n".join(f"import {m}" for m in modules)
    scoped = ",\n    ".join(f"`{m}" for m in modules)
    names = ",\n    ".join(f"`{c}" for c in constants) if constants else ""
    return f"""{imports}
import Lean.Elab.Command

open Lean Elab Command

elab "#check_noncomputable_allowlist" : command => do
  let env ← getEnv
  let scopedModules : Array Name := #[
    {scoped}
  ]
  for (declaration, _) in env.constants.toList do
    if Lean.isNoncomputable env declaration then
      if let some index := env.getModuleIdxFor? declaration then
        let owner := (env.header.modules[index]!).module
        if scopedModules.contains owner then
          liftIO <| IO.println s!"{NONCOMPUTABLE_MARKER}\\t{{owner}}\\t{{declaration}}"
  let required : Array Name := #[
    {names}
  ]
  for name in required do
    unless env.contains name do
      liftIO <| IO.println s!"{MISSING_MARKER}\\t{{name}}"

#check_noncomputable_allowlist
"""


def query(modules: list[str], constants: list[str], build: bool) -> tuple[dict[str, str], set[str]]:
    """Return scoped noncomputable declarations with owners, and missing names."""

    command = ["lake", "build", *modules] if build else ["lake", "--no-build", "build", *modules]
    result = run(command)
    if result.returncode != 0:
        print(result.stdout, end="", file=sys.stderr)
        raise SystemExit(
            "error: could not build the scoped modules" if build
            else "error: stale or missing build artifacts; rerun without --skip-build"
        )
    path = None
    try:
        with tempfile.NamedTemporaryFile(
            "w", encoding="utf-8", prefix="NoncomputableQuery_", suffix=".lean",
            dir=ROOT, delete=False,
        ) as handle:
            handle.write(render_query(modules, constants))
            path = Path(handle.name)
        result = run(["lake", "env", "lean", str(path)])
    finally:
        if path is not None:
            path.unlink(missing_ok=True)
    if result.returncode != 0:
        print(result.stdout, end="", file=sys.stderr)
        raise SystemExit("error: the Lean environment query failed")
    owners: dict[str, str] = {}
    missing: set[str] = set()
    for line in result.stdout.splitlines():
        fields = line.split("\t")
        if fields[0] == NONCOMPUTABLE_MARKER and len(fields) == 3:
            owners[fields[2]] = fields[1]
        elif fields[0] == MISSING_MARKER and len(fields) == 2:
            missing.add(fields[1])
    return owners, missing


def entry_errors(entries: list) -> list[str]:
    """Check the shape of every entry without consulting Lean."""

    errors = []
    seen: set[str] = set()
    for index, entry in enumerate(entries):
        where = f"entry {index}"
        if not isinstance(entry, dict) or set(entry) != ENTRY_FIELDS:
            errors.append(f"{where}: fields must be exactly {sorted(ENTRY_FIELDS)}")
            continue
        name, reason, lemmas = entry["declaration"], entry["reason"], entry["bridge_lemmas"]
        if not isinstance(name, str) or not name:
            errors.append(f"{where}: declaration must be a nonempty string")
            continue
        where = name
        if name in seen:
            errors.append(f"{where}: duplicate entry")
        seen.add(name)
        if not isinstance(reason, str) or not reason.strip():
            errors.append(f"{where}: reason must be a nonempty string")
        if not isinstance(lemmas, list) or not all(isinstance(x, str) and x for x in lemmas):
            errors.append(f"{where}: bridge_lemmas must be a list of names")
        elif reason != BASELINE_REASON and not lemmas:
            errors.append(f"{where}: a reviewed entry needs at least one bridge lemma")
    return errors


def baseline_names(payload: dict) -> set[str]:
    return {
        e["declaration"] for e in payload.get("declarations", [])
        if isinstance(e, dict) and e.get("reason") == BASELINE_REASON
    }


def base_payload(ref: str) -> dict | None:
    result = run(["git", "show", f"{ref}:{ALLOWLIST.as_posix()}"])
    if result.returncode != 0:
        return None
    return json.loads(result.stdout)


def valid_entries(entries: list) -> list[dict]:
    return [e for e in entries if isinstance(e, dict) and set(e) == ENTRY_FIELDS
            and isinstance(e["declaration"], str) and isinstance(e["bridge_lemmas"], list)]


def bridge_lemma_names(entries: list) -> list[str]:
    return sorted({x for e in valid_entries(entries) for x in e["bridge_lemmas"]
                   if isinstance(x, str) and x})


def check(payload: dict, modules: list[str], sections: set[str],
          owners: dict[str, str], missing: set[str], base: dict | None) -> list[str]:
    """Compare the allowlist with what the sources and the environment contain.

    ``sections`` are the scoped files using ``noncomputable section``,
    ``owners`` maps each scoped noncomputable declaration to its module,
    ``missing`` holds the bridge lemmas absent from the environment, and
    ``base`` is the allowlist at the base revision, if any.
    """

    entries = payload["declarations"]
    errors = entry_errors(entries)
    executable = set(payload.get("executable_modules", []))
    for module in sorted(executable - set(modules)):
        errors.append(f"{module}: listed as executable but not a scoped module")

    legacy = set(payload.get("legacy_noncomputable_sections", []))
    for path in sorted(sections - legacy):
        errors.append(f"{path}: new `noncomputable section`; mark declarations individually")
    for path in sorted(legacy - sections):
        errors.append(f"{path}: no longer uses `noncomputable section`; remove it from the list")

    valid = valid_entries(entries)
    listed = {e["declaration"] for e in valid}
    for name in sorted(set(owners) - listed):
        errors.append(f"{name} ({owners[name]}): noncomputable but not in the allowlist")
    for name in sorted(listed - set(owners)):
        errors.append(f"{name}: listed but not a noncomputable declaration of a scoped module")
    for name, owner in sorted(owners.items()):
        if owner in executable:
            errors.append(f"{name}: executable module {owner} must stay computable")
    for entry in valid:
        for lemma in entry["bridge_lemmas"]:
            if lemma in missing:
                errors.append(f"{entry['declaration']}: bridge lemma {lemma} does not exist")

    if base is not None:
        for name in sorted(baseline_names(payload) - baseline_names(base)):
            errors.append(f"{name}: new baseline entry; give a reason and bridge lemmas")
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--skip-build", action="store_true",
                        help="use existing build artifacts and fail if they are stale")
    parser.add_argument("--base-ref",
                        help="revision whose baseline entries may not grow, such as the PR base")
    args = parser.parse_args()

    payload = json.loads((ROOT / ALLOWLIST).read_text(encoding="utf-8"))
    if payload.get("schema") != SCHEMA_VERSION:
        print(f"error: {ALLOWLIST} must have schema {SCHEMA_VERSION}", file=sys.stderr)
        return 1
    paths = scoped_paths(payload["scope"])
    modules = [module_name(p) for p in paths]
    sections = {p.relative_to(ROOT).as_posix() for p in paths
                if SECTION_RE.search(p.read_text(encoding="utf-8"))}
    owners, missing = query(modules, bridge_lemma_names(payload["declarations"]),
                            build=not args.skip_build)
    base = base_payload(args.base_ref) if args.base_ref else None

    errors = check(payload, modules, sections, owners, missing, base)
    if errors:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        return 1
    reviewed = sum(1 for e in valid_entries(payload["declarations"])
                   if e["reason"] != BASELINE_REASON)
    print(f"noncomputable allowlist: {len(modules)} scoped modules, "
          f"{len(owners)} noncomputable declarations ({reviewed} reviewed, "
          f"{len(owners) - reviewed} baseline), {len(sections)} legacy sections")
    return 0


if __name__ == "__main__":
    sys.exit(main())
