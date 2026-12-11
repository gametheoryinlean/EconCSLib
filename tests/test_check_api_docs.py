import json
import sqlite3
from contextlib import closing
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from check_api_docs import EXTERNAL, check_docbuild_locks, check_docs  # noqa: E402


class ApiDocsTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.build = Path(self.temp.name)
        self.doc = self.build / "doc"
        for name in ("404", "foundational_types", "index", "navbar", "references", "search", "tactics"):
            self.write(name + ".html", "")
        self.write("find/index.html", "")
        self.write("EconCSLib.html", '<div id="foo"></div><a href="' + EXTERNAL + 'find/?pattern=Nat#doc">Nat</a>')
        with closing(sqlite3.connect(self.build / "api-docs.db")) as db, db:
            db.executescript("""
                CREATE TABLE modules(name TEXT);
                INSERT INTO modules VALUES ('EconCSLib');
                CREATE TABLE module_imports(importer TEXT, imported TEXT);
                INSERT INTO module_imports VALUES ('EconCSLib', 'Mathlib.Data.Nat.Basic');
            """)
        self.index = {
            "modules": {
                "EconCSLib": {"url": "./EconCSLib.html"},
                "Mathlib.Data.Nat.Basic": {"url": EXTERNAL + "Mathlib/Data/Nat/Basic.html"},
            },
            "declarations": {"foo": {"docLink": "./EconCSLib.html#foo"}},
        }
        self.write_index()

    def write(self, path, content):
        file = self.doc / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def write_index(self):
        self.write("declarations/declaration-data.bmp", json.dumps(self.index))

    def test_valid(self):
        self.assertIn("1 local modules", check_docs(self.build))

    def test_external_stub(self):
        self.write("Mathlib/Data/Nat/Basic.html", "")
        with self.assertRaisesRegex(ValueError, "unexpected/missing HTML"):
            check_docs(self.build)

    def test_broken_declaration(self):
        self.index["declarations"]["foo"]["docLink"] = "./EconCSLib.html#missing"
        self.write_index()
        with self.assertRaisesRegex(ValueError, "broken local declaration"):
            check_docs(self.build)

    def test_broken_rendered_anchor_not_in_index(self):
        p = self.doc / "EconCSLib.html"
        p.write_text(p.read_text() + '<a href="./EconCSLib.html#LE.le">≤</a>')
        with self.assertRaisesRegex(ValueError, "broken rendered local anchor"):
            check_docs(self.build)

    def test_rendered_local_links(self):
        p = self.doc / "EconCSLib.html"
        p.write_text(p.read_text() + '<a href="./EconCSLib.html#foo">foo</a>'
                     '<a href="#top">Top</a><a href="./find/?pattern=foo#doc">Search</a>')
        self.assertIn("rendered local HTML links", check_docs(self.build))

    def test_broken_rendered_page(self):
        p = self.doc / "EconCSLib.html"
        p.write_text(p.read_text() + '<a href="./EconCSLib/Absent.html">Absent</a>')
        with self.assertRaisesRegex(ValueError, "broken rendered local HTML link"):
            check_docs(self.build)

    def test_cross_page_anchor(self):
        with closing(sqlite3.connect(self.build / "api-docs.db")) as db, db:
            db.execute("INSERT INTO modules VALUES ('EconCSLib.Child')")
            db.execute("INSERT INTO module_imports VALUES ('EconCSLib', 'EconCSLib.Child')")
        self.index["modules"]["EconCSLib.Child"] = {"url": "./EconCSLib/Child.html"}
        self.write_index()
        self.write("EconCSLib/Child.html", '<a href=".././EconCSLib.html#foo">foo</a>')
        self.assertIn("2 local modules", check_docs(self.build))
        self.write("EconCSLib/Child.html", '<a href=".././EconCSLib.html#missing">foo</a>')
        with self.assertRaisesRegex(ValueError, "broken rendered local anchor"):
            check_docs(self.build)

    def test_local_module_wrongly_linked_externally(self):
        p = self.doc / "EconCSLib.html"
        p.write_text(p.read_text() + f'<a href="{EXTERNAL}EconCSLib/OptIn.html">opt-in</a>')
        with self.assertRaisesRegex(ValueError, "local module wrongly linked externally"):
            check_docs(self.build)

    def test_local_declaration_wrongly_linked_externally(self):
        p = self.doc / "EconCSLib.html"
        p.write_text(p.read_text() + f'<a href="{EXTERNAL}find/?pattern=foo#doc">foo</a>')
        with self.assertRaisesRegex(ValueError, "local declaration wrongly linked externally"):
            check_docs(self.build)

    def test_wrong_external_module(self):
        self.index["modules"]["Mathlib.Data.Nat.Basic"]["url"] = "./Mathlib/Data/Nat/Basic.html"
        self.write_index()
        with self.assertRaisesRegex(ValueError, "wrong module link"):
            check_docs(self.build)

    def test_nonlocal_importer(self):
        self.index["modules"]["EconCSLib"]["importedBy"] = ["Mathlib.Data.Nat.Basic"]
        self.write_index()
        with self.assertRaisesRegex(ValueError, "nonlocal importer"):
            check_docs(self.build)

    def test_stale_db(self):
        with closing(sqlite3.connect(self.build / "api-docs.db")) as db, db:
            db.execute("INSERT INTO modules VALUES ('EconCSLib.Obsolete')")
        with self.assertRaisesRegex(ValueError, "local import closure"):
            check_docs(self.build)


class DocbuildLockTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        for directory in ("docbuild", ".lake/packages/mathlib", ".lake/packages/doc-gen4"):
            (self.root / directory).mkdir(parents=True)
        for toolchain in ("lean-toolchain", "docbuild/lean-toolchain"):
            (self.root / toolchain).write_text("leanprover/lean4:v4.36.0\n")
        self.manifest("lake-manifest.json", {"mathlib": "m", "Cli": "c"})
        self.manifest("docbuild/lake-manifest.json", {"mathlib": "m", "Cli": "c", "doc-gen4": "d", "MD4Lean": "x"})
        self.manifest(".lake/packages/mathlib/lake-manifest.json", {"Cli": "c"})
        self.manifest(".lake/packages/doc-gen4/lake-manifest.json", {"Cli": "c", "MD4Lean": "x"})

    def manifest(self, path, revisions):
        (self.root / path).write_text(json.dumps({
            "packages": [{"type": "git", "name": k, "rev": v} for k, v in revisions.items()]
        }))

    def test_valid(self):
        check_docbuild_locks(self.root)

    def test_shared_revision_mismatch(self):
        self.manifest("docbuild/lake-manifest.json", {"mathlib": "m", "Cli": "wrong"})
        with self.assertRaisesRegex(ValueError, "docbuild lock differs"):
            check_docbuild_locks(self.root)

    def test_mathlib_transitive_revision_mismatch(self):
        self.manifest(".lake/packages/mathlib/lake-manifest.json", {"Cli": "wrong"})
        with self.assertRaisesRegex(ValueError, "root lock differs from Mathlib"):
            check_docbuild_locks(self.root)

    def test_toolchain_mismatch(self):
        (self.root / "docbuild/lean-toolchain").write_text("wrong")
        with self.assertRaisesRegex(ValueError, "docbuild toolchain differs"):
            check_docbuild_locks(self.root)


if __name__ == "__main__":
    unittest.main()
