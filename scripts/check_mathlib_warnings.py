#!/usr/bin/env python3
"""Check Lean sources, Lake diagnostics and both style linters across the library."""

from __future__ import annotations

from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

if __package__:
    from . import check_lean_placeholders as lean
else:
    import check_lean_placeholders as lean


ROOT = Path(__file__).resolve().parents[1]
ANSI = re.compile(r"\x1b\[[0-9;]*m")
OPEN_PROBLEM = re.compile(
    r"warning: EconCSLib/OpenProblem/[\w/]+\.lean:\d+:\d+: declaration uses `sorry`"
)
FORBIDDEN = {
    "set_option", "nolint", "native_decide", "withOptions", "modifyOptions",
    "withCurrHeartbeats", "withRecDepth", "maxHeartbeats", "maxRecDepth",
    "maxSynthPendingDepth", "withOptionsUnrestricted", "withAtLeastMaxRecDepth",
    "withSetOption", "withSetOptionByName",
}
OPTION_SETTER = re.compile(
    r"(?:Lean\.)?(?:Options|KVMap|Option)\.set(?:Bool|Int|Nat|Name|String|Syntax|IfNotSet)?"
)
CODE_LINE_LIMIT = 10_000
DIAGNOSTICS = {"check", "eval", "print", "reduce", "guard_msgs", "lint"}


def targets(root: Path) -> list[str]:
    sources = sorted((root / "EconCSLib").rglob("*.lean"))
    return ["EconCSLib", *(".".join(p.relative_to(root).with_suffix("").parts) for p in sources)]


def source_violations(path: Path, root: Path) -> list[str]:
    """Skip comments and literal strings, including in the standalone regression tests."""
    relative = path.relative_to(root)
    try:
        text = path.read_text(encoding="utf-8")
        spans = []
        tokens = lean.tokenize(text, interpolations=spans)
        # Interpolated terms are elaborated even when their final value is just a string.
        expressions = [(start, lean.tokenize(text[start:end])) for start, end in spans]
    except (OSError, UnicodeError, lean.LexError) as exc:
        return [f"{relative}: {exc}"]
    errors = []
    if text.count("\n") >= CODE_LINE_LIMIT:
        # Preserve literal spans (including multi-line strings), skipping comment trivia.
        code_lines = set()
        line, end = 1, 0
        for token in tokens:
            line += text.count("\n", end, token.start)
            end = token.end
            parts = text[token.start:end].split("\n")
            code_lines.update(line + i for i, part in enumerate(parts) if part.strip())
            line += len(parts) - 1
        if len(code_lines) > CODE_LINE_LIMIT:
            errors.append(f"{relative}: exceeds {CODE_LINE_LIMIT} non-comment code lines")
    for offset, stream in [(0, tokens), *expressions]:
        previous = ""
        for token in stream:
            value = token.value.removeprefix("_root_.")
            # Lean APIs may be opened or fully qualified. A domain namespace can
            # legitimately contain an unrelated option setter or heartbeat field.
            name = value.rsplit(".", 1)[-1] if value.startswith("Lean.") else value
            # Catch broad imports before building. DeclarationAudit also checks
            # the resolved imports, regardless of source spelling.
            if previous == "import" and value == "all":
                continue
            broad_import = (previous == "import" and value in {"Mathlib", "«Mathlib»"}
                            and not text.startswith(".", offset + token.end))
            if (name in FORBIDDEN or value.startswith("linter.")
                    or value in {"axiom", "axioms", "unsafe", "opaque", "partial", "extern"}
                    or OPTION_SETTER.fullmatch(value)
                    or broad_import
                    or (previous == "#" and value in DIAGNOSTICS)):
                line, column = lean.line_col(text, offset + token.start)
                errors.append(f"{relative}:{line}:{column}: disallowed Lean token {value}")
            previous = value
    # Use the same scoped proof-hole rules as the standalone placeholder audit.
    if any(marker in text for marker in ("sorry", "admit")):
        errors.extend(lean.check_file(path, root))
    return errors


def configuration_violations(root: Path) -> list[str]:
    """Keep the project-wide baseline intact, including opt-in libraries."""
    config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
    baseline = {
        "pp": {"unicode": {"fun": True}},
        "relaxedAutoImplicit": False,
        "weak": {"linter": {"mathlibStandardSet": True}},
        "maxSynthPendingDepth": 3,
    }
    errors = []
    if config.get("requiresModuleSystem") is not True or config.get("leanOptions") != baseline:
        errors.append("lakefile.toml: preserve the Lean module and Mathlib style settings")
    libs = config.get("lean_lib", [])
    # The last matching library owns a module. The narrower root must come last.
    if [lib["name"] for lib in libs] != [
        "EconCSLib", "EconCSLib.OpenProblem", "EconCSLibLinters"
    ]:
        errors.append("lakefile.toml: check the stable and open-problem library roots")
    for lib in libs:
        if lib["name"] != "EconCSLibLinters" and lib.get("plugins") != ["EconCSLibLinters:shared"]:
            errors.append(f"{lib['name']}: the long-proof plugin is required")
        if lib["name"] == "EconCSLibLinters" and (
            lib.get("roots") != ["EconCSLibLinters"] or lib.get("srcDir") != "scripts/ci"
        ):
            errors.append("lakefile.toml: unexpected linter plugin source")
        expected = {"warningAsError": True} if lib["name"] == "EconCSLib" else {}
        if lib.get("leanOptions", {}) != expected:
            errors.append(f"{lib['name']}: unexpected compiler or linter overrides")
    for section in [config, *libs]:
        if section.get("moreLeanArgs") or section.get("weakLeanArgs"):
            errors.append("lakefile.toml: do not override flags with additional Lean arguments")
    for name in ("nolints-style.txt", "nolints.json"):
        path = root / "scripts" / name
        if path.exists() and path.read_text(encoding="utf-8").strip() not in ("", "[]"):
            errors.append(f"{name}: linter exceptions are not allowed")
    return errors


def diagnostics(output: str) -> tuple[set[str], set[str]]:
    """Deduplicate cached replays, keeping all unexpected warnings and Lean suggestions."""
    unexpected, open_problems = set(), set()
    for line in ANSI.sub("", output).splitlines():
        line = line.strip().replace("\\", "/")
        if OPEN_PROBLEM.fullmatch(line):
            open_problems.add(line)
        elif line.startswith(("warning:", "info: EconCSLib/", "info: EconCSLib.lean:")):
            unexpected.add(line)
    return unexpected, open_problems


def expected_open_warnings(root: Path) -> set[str]:
    """Match Lean's warning at each declaration name to an allowed answer slot."""
    expected = set()
    for path in (root / "EconCSLib/OpenProblem").rglob("*.lean"):
        relative = path.relative_to(root)
        text = path.read_text(encoding="utf-8")
        tokens = lean.tokenize(text)
        allowed = lean.allowed_positions(tokens, relative)
        quoted = lean.quotation_positions(tokens)
        name = None
        for i, token in enumerate(tokens):
            if i in quoted:
                continue
            if lean.command_boundary(tokens, i):
                name = (tokens[i + 1] if token.value in {"theorem", "lemma"}
                        and i + 1 < len(tokens) else None)
            if name is not None and token.start in allowed:
                line, col = lean.line_col(text, name.start)
                expected.add(f"warning: {relative.as_posix()}:{line}:{col - 1}: "
                             "declaration uses `sorry`")
    return expected


def run(command: list[str], *, building: bool = False,
        expected: set[str] | None = None) -> int:
    result = subprocess.run(
        command, cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    sys.stdout.write(result.stdout)
    if result.returncode:
        return result.returncode
    unexpected, open_problems = diagnostics(result.stdout)
    if building:
        if expected is not None:
            unexpected.update(open_problems - expected)
            unexpected.update(f"missing diagnostic: {line}" for line in expected - open_problems)
        print(f"{len(command) - 2} modules, {len(unexpected)} unexpected diagnostics, "
              f"{len(open_problems)} open-problem placeholders.")
    elif open_problems:
        unexpected.update(open_problems)
    if unexpected:
        print("\n".join(sorted(unexpected)), file=sys.stderr)
        return 1
    return 0


def lint_declarations(modules: list[str]) -> int:
    """Lint the union of all modules once, without changing any public aggregate."""
    build = ROOT / ".lake/build/lib/lean"
    # runLinter locates the package by the first component of the module name.
    with TemporaryDirectory(prefix="StyleAudit", dir=build / "EconCSLib") as directory:
        source = Path(directory) / "All.lean"
        source.write_text("module\n" + "".join(f"public import {m}\n" for m in modules),
                          encoding="utf-8")
        module = ".".join(source.relative_to(build).with_suffix("").parts)
        code = run(["lake", "env", "lean", f"--root={build}", "-o",
                    str(source.with_suffix(".olean")), str(source)])
        return code or run(["lake", "exe", "runLinter", "--no-build", module])


def main() -> int:
    errors = configuration_violations(ROOT)
    modules = targets(ROOT)
    sources = [ROOT.joinpath(*m.split(".")).with_suffix(".lean") for m in modules]
    for path in [*sources, *sorted((ROOT / "tests").rglob("*.lean"))]:
        errors.extend(source_violations(path, ROOT))
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    return (run(["lake", "build", *modules], building=True, expected=expected_open_warnings(ROOT))
            or run(["lake", "exe", "lint-style", *modules])
            or lint_declarations(modules)
            or run(["lake", "env", "lean", "-DwarningAsError=true", "--run",
                    "scripts/ci/DeclarationAudit.lean", *modules]))


if __name__ == "__main__":
    sys.exit(main())
