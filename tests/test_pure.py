"""Rejections at the Aeneas/export boundary, independent of the external tools."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "backend"))
from emitter import Emitter, Unsupported
from pure import read_pure


class ExportTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "program.json"
        self.fn = dict(
            id="0",
            name="test::yes",
            local=True,
            params=[0, 0, 0],
            span=["lib.rs", [1, 0], [1, 30]],
            args=[],
            out="bool",
            body=[[], ["bool", ["lit", "true"]]],
        )
        self.doc = dict(
            format="aeneas.pure", version=1, backend="Lean", types=[], functions=[self.fn]
        )

    def read(self, **override):
        self.path.write_text(json.dumps(self.doc | override))
        return read_pure(self.path, ["0"])

    def test_decodes(self):
        self.assertEqual(self.read()["functions"], [self.fn])

    def test_wrong_header(self):
        for key, value in [
            ("format", "other"),
            ("version", 2),
            ("version", True),
            ("backend", "F*"),
        ]:
            with self.subTest(key=key, value=value), self.assertRaises(Unsupported):
                self.read(**{key: value})

    def test_duplicate_key(self):
        self.path.write_text('{"version": 2, "version": 1}')
        with self.assertRaisesRegex(Unsupported, "duplicate JSON key"):
            read_pure(self.path, [])

    def test_bad_declarations(self):
        for functions in (
            [],
            [self.fn, self.fn],
            [self.fn | {"local": False}],
            [self.fn | {"body": None}],
            [self.fn | {"params": [1, 0, 0]}],
            [self.fn | {"args": ["u32"]}],
            [self.fn | {"out": "u32"}],
        ):
            with self.subTest(functions=functions), self.assertRaises(Unsupported):
                self.read(functions=functions)

    def test_unknown_syntax_and_calls(self):
        for term in (
            ["unsupported", "future"],
            ["future"],
            ["app"],
            ["var", -1, 0],
            ["call", "2", [], []],
            ["call", "0", ["u32"], []],
        ):
            self.fn["body"][1][1] = term
            with self.subTest(term=term), self.assertRaises(Unsupported):
                self.read()

    def test_malformed_input(self):
        for text in ("{", "null", "[]", '{"version": 1}'):
            self.path.write_text(text)
            with self.subTest(text=text), self.assertRaises(Unsupported):
                read_pure(self.path, [])

    def test_no_implicit_wrapping(self):
        for mode in ("wrap", "ub", "future"):
            with self.subTest(mode=mode), self.assertRaises(Unsupported):
                Emitter.operator(["add", "u32", mode], ["x", "y"], ["result", "u32"])


if __name__ == "__main__":
    unittest.main()
