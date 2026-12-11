import json
import sqlite3
from contextlib import closing
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from check_api_docs import EXTERNAL, check_docs  # noqa: E402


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

    def test_wrong_external_module(self):
        self.index["modules"]["Mathlib.Data.Nat.Basic"]["url"] = "./Mathlib/Data/Nat/Basic.html"
        self.write_index()
        with self.assertRaisesRegex(ValueError, "wrong module link"):
            check_docs(self.build)

    def test_stale_db(self):
        with closing(sqlite3.connect(self.build / "api-docs.db")) as db, db:
            db.execute("INSERT INTO modules VALUES ('EconCSLib.Obsolete')")
        with self.assertRaisesRegex(ValueError, "local import closure"):
            check_docs(self.build)


if __name__ == "__main__":
    unittest.main()
