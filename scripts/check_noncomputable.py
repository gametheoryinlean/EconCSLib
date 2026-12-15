#!/usr/bin/env python3
"""Check noncomputable declarations against the reviewed allowlist.

The allowlist ``scripts/noncomputable_allowlist.json`` covers the modules
selected by its ``scope``. Every noncomputable declaration owned by a scoped
module needs exactly one entry, and every entry must name a declaration that
is currently noncomputable in a scoped module. An entry has three fields:

* ``declaration``: the full Lean name;
* ``reason``: why the declaration cannot be computable and which computable
  data it is built from;
* ``bridge_lemmas``: theorems tying it to the computable layer. A reviewed
  entry needs at least one, and each must be a theorem in the environment.

Entries whose reason is ``"baseline"`` record declarations that predate the
policy and may have no bridge lemmas. Modules listed in ``executable_modules``
may own no noncomputable declaration. ``legacy_noncomputable_sections``
counts, per file, the ``noncomputable section`` commands that predate the
policy; no other file or command may use one. Every library module must be
covered by a ``scope.include`` or ``scope.exclude`` prefix, or be listed in
``scope.aggregates``: modules that only import others and own no declaration.

Names are matched inside Lean, so the checker never relies on how Lean
prints them. With ``--base-ref`` the configuration at that revision bounds the
current one: new baseline entries, more legacy sections, fewer executable
modules, a removed include prefix or a new exclude prefix fail unless
``--allow-policy-relaxation`` is given. The comparison is deliberately
syntactic: any new exclusion needs approval, even for a module that was never
in scope. An empty or unresolvable revision fails; an allowlist absent at a
resolvable revision is the initial adoption and is reported as such.

Declarations are found with ``Lean.isNoncomputable`` on the elaborated
environment, so declarations made noncomputable by an enclosing section are
seen as well. Human review still judges whether a reason is sound and whether
the bridge theorems are mathematically relevant.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWLIST = Path("scripts/noncomputable_allowlist.json")
SCHEMA_VERSION = 2
ENTRY_FIELDS = {"declaration", "reason", "bridge_lemmas"}
TOP_FIELDS = {"schema", "scope", "executable_modules",
              "legacy_noncomputable_sections", "declarations"}
SCOPE_FIELDS = {"include", "exclude", "aggregates"}
BASELINE_REASON = "baseline"
NAME_RE = re.compile(r"[^\s.«»`\"\\]+(\.[^\s.«»`\"\\]+)*")
LEADING_ZERO_RE = re.compile(r"(^|\.)0\d")
SECTION_RE = re.compile(r"(?<![\w.'])noncomputable\s+section(?![\w'])")
MARKER = "__NONCOMPUTABLE_AUDIT__"


# Configuration ---------------------------------------------------------------

def is_name(value: object) -> bool:
    """A plain dotted Lean name. All-digit components denote numbers, so they
    must be canonical: ``0`` but not ``00``."""

    return (isinstance(value, str) and NAME_RE.fullmatch(value) is not None
            and LEADING_ZERO_RE.search(value) is None)


def name_list_errors(value: object, where: str) -> list[str]:
    if not isinstance(value, list):
        return [f"{where}: must be a list"]
    errors = [f"{where}: {x!r} is not a Lean name" for x in value if not is_name(x)]
    if len({x for x in value if isinstance(x, str)}) != len(value):
        errors.append(f"{where}: duplicate items")
    return errors


def entry_errors(entries: list) -> list[str]:
    errors = []
    seen: set[str] = set()
    for index, entry in enumerate(entries):
        where = f"entry {index}"
        if not isinstance(entry, dict) or set(entry) != ENTRY_FIELDS:
            errors.append(f"{where}: fields must be exactly {sorted(ENTRY_FIELDS)}")
            continue
        name, reason, lemmas = entry["declaration"], entry["reason"], entry["bridge_lemmas"]
        if not is_name(name):
            errors.append(f"{where}: declaration {name!r} is not a Lean name")
            continue
        where = name
        if name in seen:
            errors.append(f"{where}: duplicate entry")
        seen.add(name)
        if not isinstance(reason, str) or not reason.strip():
            errors.append(f"{where}: reason must be a nonempty string")
            continue
        lemma_errors = name_list_errors(lemmas, f"{where}: bridge_lemmas")
        errors += lemma_errors
        if not lemma_errors and reason != BASELINE_REASON and not lemmas:
            errors.append(f"{where}: a reviewed entry needs at least one bridge lemma")
    return errors


def structure_errors(payload: object) -> list[str]:
    """Validate the whole file before Lean is consulted."""

    if not isinstance(payload, dict):
        return ["allowlist: top level must be an object"]
    errors = []
    if set(payload) != TOP_FIELDS:
        return [f"allowlist: fields must be exactly {sorted(TOP_FIELDS)}"]
    if payload["schema"] != SCHEMA_VERSION:
        errors.append(f"allowlist: schema must be {SCHEMA_VERSION}")
    scope = payload["scope"]
    if not isinstance(scope, dict) or set(scope) != SCOPE_FIELDS:
        errors.append(f"scope: fields must be exactly {sorted(SCOPE_FIELDS)}")
    else:
        for key in sorted(SCOPE_FIELDS):
            errors += name_list_errors(scope[key], f"scope.{key}")
    errors += name_list_errors(payload["executable_modules"], "executable_modules")
    legacy = payload["legacy_noncomputable_sections"]
    if not isinstance(legacy, dict) or not all(
            k.endswith(".lean") and type(v) is int and v > 0 for k, v in legacy.items()):
        errors.append("legacy_noncomputable_sections: must map .lean paths to positive counts")
    if not isinstance(payload["declarations"], list):
        return errors + ["declarations: must be a list"]
    return errors + entry_errors(payload["declarations"])


# Sources ---------------------------------------------------------------------

def module_name(path: Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def has_prefix(module: str, prefix: str) -> bool:
    return module == prefix or module.startswith(prefix + ".")


def in_scope(module: str, scope: dict) -> bool:
    return any(has_prefix(module, p) for p in scope["include"]) and not any(
        has_prefix(module, p) for p in scope["exclude"])


def classification_errors(modules: list[str], scope: dict) -> list[str]:
    """Every module must be covered by a scope prefix or be a listed aggregate."""

    covered = scope["include"] + scope["exclude"]
    errors = [f"{m}: not classified; add it to scope.include or scope.exclude"
              for m in modules
              if m not in scope["aggregates"] and not any(has_prefix(m, p) for p in covered)]
    errors += [f"{m}: listed in scope.aggregates but not a library module"
               for m in scope["aggregates"] if m not in modules]
    return errors


def code_text(source: str) -> str:
    """Return Lean source with comments and string and character literals blanked."""

    out: list[str] = []
    i, n, depth = 0, len(source), 0
    while i < n:
        if depth:
            if source.startswith("/-", i):
                depth, i = depth + 1, i + 2
            elif source.startswith("-/", i):
                depth, i = depth - 1, i + 2
                if not depth:
                    out.append(" ")
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth, i = 1, i + 2
        elif source.startswith("--", i):
            end = source.find("\n", i)
            i = n if end < 0 else end
        elif source[i] == "«":
            end = source.find("»", i + 1)
            i = n if end < 0 else end + 1
            out.append("x")
        elif source[i] == "r" and not (out and (out[-1].isalnum() or out[-1] in "_'!?")) and (
                raw := re.match(r'r(#*)"', source[i:])):
            close = '"' + raw.group(1)
            end = source.find(close, i + raw.end())
            i = n if end < 0 else end + len(close)
            out.append(" ")
        elif source[i] == '"':
            i += 1
            while i < n and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif source[i] == "'" and not (out and (out[-1].isalnum() or out[-1] in "_'!?")):
            match = re.match(r"'(?:\\[^']*|[^'\\])'", source[i:])
            i += match.end() if match else 1
            out.append(" ")
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def count_sections(source: str) -> int:
    return len(SECTION_RE.findall(code_text(source)))


# Lean query ------------------------------------------------------------------

@dataclass
class QueryResult:
    """Unlisted declarations by name, and one record per entry and bridge."""

    unlisted: dict[str, str] = field(default_factory=dict)
    entries: list[tuple[str, str]] = field(default_factory=list)
    bridges: list[str] = field(default_factory=list)
    aggregates: list[int] = field(default_factory=list)


def lean_strings(values: list[str]) -> str:
    return ",\n    ".join(json.dumps(v, ensure_ascii=False) for v in values)


def render_query(modules: list[str], entries: list[str], bridges: list[str],
                 aggregates: list[str]) -> str:
    """Lean source that reports entries and bridges by index, not by printed name."""

    imports = "\n".join(f"import {m}" for m in modules + aggregates)
    return f"""{imports}
import Lean.Elab.Command

open Lean Elab Command

private def parseAuditName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun n c =>
    if !c.isEmpty && c.all Char.isDigit then .num n c.toNat! else .str n c

elab "#check_noncomputable_allowlist" : command => do
  let env ← getEnv
  let scopedNames : Array String := #[
    {lean_strings(modules)}
  ]
  let entries : Array String := #[
    {lean_strings(entries)}
  ]
  let bridges : Array String := #[
    {lean_strings(bridges)}
  ]
  let aggregates : Array String := #[
    {lean_strings(aggregates)}
  ]
  let scopedModules := scopedNames.map parseAuditName
  let listed : NameSet := entries.foldl (fun s e => s.insert (parseAuditName e)) {{}}
  let owner? (n : Name) : Option Name :=
    (env.getModuleIdxFor? n).map fun i => (env.header.modules[i]!).module
  let mut unlisted := 0
  for (declaration, _) in env.constants.toList do
    if Lean.isNoncomputable env declaration && !listed.contains declaration then
      if let some owner := owner? declaration then
        if scopedModules.contains owner then
          unlisted := unlisted + 1
          liftIO <| IO.println s!"{MARKER}\\tunlisted\\t{{owner}}\\t{{declaration}}"
  let mut i := 0
  for entry in entries do
    let n := parseAuditName entry
    let status :=
      if !env.contains n then "absent\\t-"
      else if !Lean.isNoncomputable env n then "computable\\t-"
      else match owner? n with
        | none => "external\\t-"
        | some owner =>
            if scopedModules.contains owner then s!"noncomputable\\t{{owner}}"
            else s!"out_of_scope\\t{{owner}}"
    liftIO <| IO.println s!"{MARKER}\\tentry\\t{{i}}\\t{{status}}"
    i := i + 1
  i := 0
  for bridge in bridges do
    let kind := match env.find? (parseAuditName bridge) with
      | none => "missing"
      | some (.thmInfo _) => "theorem"
      | some _ => "not_theorem"
    liftIO <| IO.println s!"{MARKER}\\tbridge\\t{{i}}\\t{{kind}}"
    i := i + 1
  i := 0
  for aggregate in aggregates do
    let owned := match env.getModuleIdx? (parseAuditName aggregate) with
      | none => 0
      | some idx => (env.constants.toList.filter fun (entry : Name × ConstantInfo) =>
          env.getModuleIdxFor? entry.1 == some idx).length
    liftIO <| IO.println s!"{MARKER}\\taggregate\\t{{i}}\\t{{owned}}"
    i := i + 1
  liftIO <| IO.println s!"{MARKER}\\tdone\\t{{entries.size}}\\t{{bridges.size}}\\t{{aggregates.size}}\\t{{unlisted}}"

#check_noncomputable_allowlist
"""


def parse_query(output: str, entries: int, bridges: int, aggregates: int = 0) -> QueryResult:
    """Parse the audit records; every expected record must arrive before ``done``."""

    result = QueryResult()
    done = None
    for line in output.splitlines():
        if not line.startswith(MARKER + "\t"):
            continue
        fields = line.split("\t")[1:]
        kind = fields[0]
        if done is not None:
            raise ValueError(f"audit record after completion {line!r}")
        if kind == "unlisted" and len(fields) == 3 and fields[2] not in result.unlisted:
            result.unlisted[fields[2]] = fields[1]
        elif kind == "entry" and len(fields) == 4 and fields[1] == str(len(result.entries)):
            result.entries.append((fields[2], fields[3]))
        elif kind == "bridge" and len(fields) == 3 and fields[1] == str(len(result.bridges)):
            result.bridges.append(fields[2])
        elif (kind == "aggregate" and len(fields) == 3
              and fields[1] == str(len(result.aggregates)) and fields[2].isdigit()):
            result.aggregates.append(int(fields[2]))
        elif kind == "done" and len(fields) == 5 and all(x.isdigit() for x in fields[1:]):
            done = tuple(int(x) for x in fields[1:])
        else:
            raise ValueError(f"malformed audit record {line!r}")
    expected = (entries, bridges, aggregates, len(result.unlisted))
    got = (len(result.entries), len(result.bridges), len(result.aggregates))
    if done != expected or got != expected[:3]:
        raise ValueError(f"incomplete audit output: completion record {done}, expected {expected}")
    return result


def run(command: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(command, cwd=ROOT, check=False, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def query(modules: list[str], entries: list[str], bridges: list[str],
          build: bool, aggregates: list[str] = ()) -> QueryResult:
    """Build the scoped modules, then query the elaborated environment."""

    aggregates = list(aggregates)
    targets = modules + aggregates
    command = ["lake", "build", *targets] if build else ["lake", "--no-build", "build", *targets]
    result = run(command)
    if result.returncode != 0:
        print(result.stdout, end="", file=sys.stderr)
        raise SystemExit("error: could not build the scoped modules" if build else
                         "error: stale or missing build artifacts; rerun without --skip-build")
    path = None
    try:
        with tempfile.NamedTemporaryFile("w", encoding="utf-8", prefix="NoncomputableQuery_",
                                         suffix=".lean", dir=ROOT, delete=False) as handle:
            handle.write(render_query(modules, entries, bridges, aggregates))
            path = Path(handle.name)
        result = run(["lake", "env", "lean", str(path)])
    finally:
        if path is not None:
            path.unlink(missing_ok=True)
    if result.returncode != 0:
        print(result.stdout, end="", file=sys.stderr)
        raise SystemExit("error: the Lean environment query failed")
    try:
        return parse_query(result.stdout, len(entries), len(bridges), len(aggregates))
    except ValueError as error:
        raise SystemExit(f"error: {error}")


# Comparison ------------------------------------------------------------------

def bridge_names(payload: dict) -> list[str]:
    return sorted({x for e in payload["declarations"] for x in e["bridge_lemmas"]})


def baseline_names(payload: dict) -> set[str]:
    return {e["declaration"] for e in payload["declarations"] if e["reason"] == BASELINE_REASON}


def relaxations(payload: dict, base: dict) -> list[str]:
    """Ways in which the current policy is weaker than the one at the base."""

    found = [f"{name}: new baseline entry; give a reason and bridge lemmas"
             for name in sorted(baseline_names(payload) - baseline_names(base))]
    old = base["legacy_noncomputable_sections"]
    for path, count in sorted(payload["legacy_noncomputable_sections"].items()):
        if count > old.get(path, 0):
            found.append(f"{path}: legacy `noncomputable section` count grew to {count}")
    for module in sorted(set(base["executable_modules"]) - set(payload["executable_modules"])):
        found.append(f"{module}: removed from executable_modules")
    for prefix in sorted(set(base["scope"]["include"]) - set(payload["scope"]["include"])):
        found.append(f"{prefix}: removed from scope.include")
    for prefix in sorted(set(payload["scope"]["exclude"]) - set(base["scope"]["exclude"])):
        found.append(f"{prefix}: added to scope.exclude")
    return found


def check(payload: dict, all_modules: list[str], sections: dict[str, int],
          result: QueryResult) -> list[str]:
    """Compare a well-formed allowlist with the sources and the environment.

    ``all_modules`` lists every library module, ``sections`` counts the
    ``noncomputable section`` commands of each scoped file, and ``result`` is
    the Lean query for the scoped modules.
    """

    scope = payload["scope"]
    errors = classification_errors(all_modules, scope)
    scoped = {m for m in all_modules if in_scope(m, scope)}
    executable = set(payload["executable_modules"])
    for module in sorted(executable - scoped):
        errors.append(f"{module}: listed as executable but not a scoped module")

    legacy = payload["legacy_noncomputable_sections"]
    for path in sorted(set(sections) | set(legacy)):
        found, allowed = sections.get(path, 0), legacy.get(path, 0)
        if found > allowed:
            errors.append(f"{path}: {found} `noncomputable section` commands, {allowed} allowed; "
                          "mark declarations individually")
        elif found < allowed:
            errors.append(f"{path}: {found} `noncomputable section` commands, {allowed} listed; "
                          "lower the legacy count")

    for module, owned in zip(scope["aggregates"], result.aggregates, strict=True):
        if owned:
            errors.append(f"{module}: an aggregate must own no declaration, found {owned}")
    for name, owner in sorted(result.unlisted.items()):
        errors.append(f"{name} ({owner}): noncomputable but not in the allowlist")
    for entry, (status, owner) in zip(payload["declarations"], result.entries, strict=True):
        name = entry["declaration"]
        if status != "noncomputable":
            where = f" ({owner})" if owner != "-" else ""
            errors.append(f"{name}: listed but {status.replace('_', ' ')}{where}; remove the entry")
        elif owner in executable:
            errors.append(f"{name}: executable module {owner} must stay computable")
    kinds = dict(zip(bridge_names(payload), result.bridges, strict=True))
    for entry in payload["declarations"]:
        for lemma in entry["bridge_lemmas"]:
            if kinds[lemma] == "missing":
                errors.append(f"{entry['declaration']}: bridge lemma {lemma} does not exist")
            elif kinds[lemma] != "theorem":
                errors.append(f"{entry['declaration']}: bridge lemma {lemma} is not a theorem")
    return errors


# Base revision ---------------------------------------------------------------

def base_payload(ref: str, runner=None) -> dict | None:
    """Return the allowlist at ``ref``; ``None`` only if that commit predates it.

    Any other failure to resolve or read the revision is an error.
    """

    runner = runner or run
    commit = runner(["git", "rev-parse", "--verify", "--quiet", f"{ref}^{{commit}}"])
    if commit.returncode != 0 or not commit.stdout.strip():
        raise SystemExit(f"error: base revision {ref!r} does not resolve to a commit")
    sha = commit.stdout.strip()
    listing = runner(["git", "ls-tree", "--name-only", sha, "--", ALLOWLIST.as_posix()])
    if listing.returncode != 0:
        raise SystemExit(f"error: cannot list the tree of base revision {sha}")
    if not listing.stdout.strip():
        return None
    shown = runner(["git", "show", f"{sha}:{ALLOWLIST.as_posix()}"])
    if shown.returncode != 0:
        raise SystemExit(f"error: cannot read {ALLOWLIST} at {sha}")
    try:
        payload = json.loads(shown.stdout)
    except json.JSONDecodeError as error:
        raise SystemExit(f"error: the allowlist at {sha} is not JSON: {error}")
    errors = structure_errors(payload)
    if errors:
        raise SystemExit(f"error: the allowlist at {sha} is malformed: {errors[0]}")
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--skip-build", action="store_true",
                        help="use existing build artifacts and fail if they are stale")
    parser.add_argument("--base-ref", help="revision whose policy the current one may not weaken")
    parser.add_argument("--allow-policy-relaxation", action="store_true",
                        help="report weakenings relative to --base-ref instead of failing")
    args = parser.parse_args()

    try:
        payload = json.loads((ROOT / ALLOWLIST).read_text(encoding="utf-8"))
    except json.JSONDecodeError as error:
        print(f"error: {ALLOWLIST} is not JSON: {error}", file=sys.stderr)
        return 1
    errors = structure_errors(payload)
    if errors:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        return 1

    notices = []
    if args.base_ref is not None:
        if not args.base_ref.strip():
            parser.error("--base-ref must name a revision")
        base = base_payload(args.base_ref)
        if base is None:
            notices.append(f"no allowlist at {args.base_ref}: initial adoption, nothing to compare")
        elif args.allow_policy_relaxation:
            notices += [f"approved relaxation: {w}" for w in relaxations(payload, base)]
        else:
            errors += relaxations(payload, base)

    paths = sorted((ROOT / "EconCSLib").rglob("*.lean"))
    all_modules = [module_name(p) for p in paths]
    scoped_paths = [p for p, m in zip(paths, all_modules) if in_scope(m, payload["scope"])]
    sections = {}
    for path in scoped_paths:
        count = count_sections(path.read_text(encoding="utf-8"))
        if count:
            sections[path.relative_to(ROOT).as_posix()] = count

    entries = [e["declaration"] for e in payload["declarations"]]
    result = query([module_name(p) for p in scoped_paths], entries, bridge_names(payload),
                   build=not args.skip_build, aggregates=payload["scope"]["aggregates"])
    errors += check(payload, all_modules, sections, result)

    for notice in notices:
        print(f"notice: {notice}")
    if errors:
        for error in errors:
            print(f"error: {error}", file=sys.stderr)
        return 1
    reviewed = sum(1 for e in payload["declarations"] if e["reason"] != BASELINE_REASON)
    print(f"noncomputable allowlist: {len(scoped_paths)} scoped modules, {len(entries)} "
          f"noncomputable declarations ({reviewed} reviewed, {len(entries) - reviewed} "
          f"baseline), {sum(sections.values())} legacy sections")
    return 0


if __name__ == "__main__":
    sys.exit(main())
