#!/usr/bin/env python3
"""Check an EconCSLib doc-gen4 v4.36 build without relying on the hosted site.

Verify the SQLite module set, generated pages, local declaration index targets,
rendered local HTML links/anchors, and external module URL scheme. External documentation contents are versioned
independently and are not downloaded by this check.
"""
from __future__ import annotations

import json
import posixpath
import sqlite3
from contextlib import closing
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlsplit

EXTERNAL = "https://leanprover-community.github.io/mathlib4_docs/"


class Page(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.ids: set[str] = set()
        self.links: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        data = dict(attrs)
        if data.get("id") is not None:
            self.ids.add(data["id"])
        if tag == "a" and data.get("href") is not None:
            self.links.append(data["href"])


def own_module(name: str) -> bool:
    return name == "EconCSLib" or name.startswith("EconCSLib.")


def module_path(name: str) -> str:
    return name.replace(".", "/") + ".html"


def check_page_links(pages: dict[str, Page], local_declarations: set[str]) -> int:
    """Verify local HTML links, including anchors absent from the search index.

    Non-HTML resources and external URLs are out of scope. The special HTML
    fragment #top is valid without an element with that ID. The find/ redirect
    uses a script-controlled fragment, not an HTML declaration anchor.
    """
    verified = 0
    for source, page in sorted(pages.items()):
        for href in page.links:
            url = urlsplit(href)
            if href.startswith(EXTERNAL):
                relative = unquote(url.path.removeprefix(urlsplit(EXTERNAL).path))
                if relative == "EconCSLib.html" or relative.startswith("EconCSLib/"):
                    raise ValueError(f"local module wrongly linked externally: {source}: {href}")
                if relative == "find/" and url.fragment == "doc":
                    if any(name in local_declarations for name in parse_qs(url.query).get("pattern", [])):
                        raise ValueError(f"local declaration wrongly linked externally: {source}: {href}")
            if url.scheme or url.netloc:
                continue
            path, fragment = unquote(url.path), unquote(url.fragment)
            if path and not path.endswith(".html"):
                continue
            if not path and not fragment:
                continue
            target = posixpath.normpath(posixpath.join(posixpath.dirname(source), path)) if path else source
            if target not in pages:
                raise ValueError(f"broken rendered local HTML link: {source}: {href}")
            if fragment and fragment.lower() != "top" and fragment not in pages[target].ids:
                raise ValueError(f"broken rendered local anchor: {source}: {href}")
            verified += 1
    return verified


def check_docbuild_locks(root: Path) -> None:
    """Reject mismatched toolchains or revisions in shared Lake dependencies."""
    def revisions(path: Path) -> dict[str, str]:
        packages = json.loads(path.read_text(encoding="utf-8"))["packages"]
        return {p["name"]: p["rev"] for p in packages if p["type"] == "git"}

    nested = root / "docbuild"
    packages = root / ".lake" / "packages"
    main_revs = revisions(root / "lake-manifest.json")
    doc_revs = revisions(nested / "lake-manifest.json")
    for label, deps in (
        ("EconCSLib", main_revs),
        ("doc-gen4", revisions(packages / "doc-gen4" / "lake-manifest.json")),
    ):
        for name, rev in deps.items():
            if doc_revs.get(name) != rev:
                raise ValueError(f"docbuild lock differs for {label} dependency {name}")
    for name, rev in revisions(packages / "mathlib" / "lake-manifest.json").items():
        if main_revs.get(name) != rev:
            raise ValueError(f"root lock differs from Mathlib dependency {name}")
    if (root / "lean-toolchain").read_bytes() != (nested / "lean-toolchain").read_bytes():
        raise ValueError("docbuild toolchain differs from EconCSLib")


def check_docs(build: Path) -> str:
    """Raise ValueError on inconsistent output, returning an audit summary."""
    doc = build / "doc"
    index = json.loads((doc / "declarations/declaration-data.bmp").read_text(encoding="utf-8"))
    with closing(sqlite3.connect((build / "api-docs.db").resolve().as_uri() + "?mode=ro", uri=True)) as db:
        if db.execute("PRAGMA integrity_check").fetchall() != [("ok",)]:
            raise ValueError("documentation SQLite database failed integrity_check")
        modules = {name for (name,) in db.execute("SELECT name FROM modules")}
        closure = {name for (name,) in db.execute("""
            WITH RECURSIVE imported(name) AS (
                SELECT 'EconCSLib'
                UNION
                SELECT mi.imported FROM module_imports mi JOIN imported i ON mi.importer = i.name
            ) SELECT name FROM imported
        """) if own_module(name)}
    if modules != closure or not modules or not all(map(own_module, modules)):
        raise ValueError("documentation database does not match EconCSLib's local import closure")

    paths = {module_path(n) for n in modules}
    actual = {str(p.relative_to(doc).as_posix()) for p in doc.rglob("*.html")}
    static = {"404.html", "foundational_types.html", "index.html", "navbar.html",
              "references.html", "search.html", "tactics.html", "find/index.html"}
    if actual != paths | static:
        raise ValueError(f"unexpected/missing HTML pages: {sorted(actual ^ (paths | static))}")
    if {n for n in index["modules"] if own_module(n)} != modules:
        raise ValueError("search index's local modules do not match database")

    external_modules = 0
    for name, entry in index["modules"].items():
        expected = ("./" + module_path(name) if own_module(name) else
                    EXTERNAL + "/".join(quote(p, safe="-._~") for p in name.split(".")) + ".html")
        if entry["url"] != expected:
            raise ValueError(f"wrong module link for {name}: {entry['url']}")
        # importedBy.js prefixes these URLs with SITE_ROOT, so the importers
        # must be modules in this generated local site (including for entries
        # describing external imported modules).
        if any(importer not in modules for importer in entry.get("importedBy", [])):
            raise ValueError(f"nonlocal importer in search index: {name}")
        external_modules += not own_module(name)

    pages = {}
    external_declarations = 0
    for path in sorted(paths | static):
        page = Page()
        page.feed((doc / path).read_text(encoding="utf-8"))
        pages[path] = page
        if path in paths:
            external_declarations += sum(
                link.startswith(EXTERNAL + "find/?pattern=") and link.endswith("#doc")
                for link in page.links)
    if not external_modules or not external_declarations:
        raise ValueError("external module or declaration links are missing")
    for name, declaration in index["declarations"].items():
        url = urlsplit(declaration["docLink"])
        path = unquote(url.path).removeprefix("./")
        if url.scheme or url.netloc or path not in paths or unquote(url.fragment) not in pages[path].ids:
            raise ValueError(f"broken local declaration index target: {name}: {declaration['docLink']}")
    rendered_links = check_page_links(pages, set(index["declarations"]))
    return (f"{len(modules)} local modules, {len(index['declarations'])} declaration anchors, "
            f"{rendered_links} rendered local HTML links, "
            f"{external_modules} external imported modules, {external_declarations} external declaration links")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="docbuild/.lake/build")
    print("[ok]", check_docs(parser.parse_args().build))
