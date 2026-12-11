#!/usr/bin/env python3
"""Check an EconCSLib doc-gen4 v4.36 build without relying on the hosted site.

Verify the SQLite module set, generated pages, local declaration index targets
and external module URL scheme. External documentation contents are versioned
independently and are not downloaded by this check.
"""
from __future__ import annotations

import json
import sqlite3
from contextlib import closing
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import quote, unquote, urlsplit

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


def check_docs(build: Path) -> str:
    """Raise ValueError on inconsistent output, returning an audit summary."""
    doc = build / "doc"
    index = json.loads((doc / "declarations/declaration-data.bmp").read_text())
    with closing(sqlite3.connect((build / "api-docs.db").resolve().as_uri() + "?mode=ro", uri=True)) as db:
        if db.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
            raise ValueError("documentation SQLite database failed quick_check")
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
        external_modules += not own_module(name)

    pages = {}
    external_declarations = 0
    for path in paths:
        page = Page()
        page.feed((doc / path).read_text())
        pages[path] = page
        external_declarations += sum(
            link.startswith(EXTERNAL + "find/?pattern=") and link.endswith("#doc")
            for link in page.links)
    if not external_modules or not external_declarations:
        raise ValueError("external module or declaration links are missing")
    for name, declaration in index["declarations"].items():
        url = urlsplit(declaration["docLink"])
        path = unquote(url.path).removeprefix("./")
        if url.scheme or url.netloc or path not in pages or unquote(url.fragment) not in pages[path].ids:
            raise ValueError(f"broken local declaration index target: {name}: {declaration['docLink']}")
    return (f"{len(modules)} local modules, {len(index['declarations'])} declaration anchors, "
            f"{external_modules} external imported modules, {external_declarations} external declaration links")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path, help="docbuild/.lake/build")
    print("[ok]", check_docs(parser.parse_args().build))
