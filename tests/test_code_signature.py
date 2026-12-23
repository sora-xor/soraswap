# SPDX-License-Identifier: Apache-2.0
"""Synthetic compact CNTR schemas for the bytecode import boundary."""
from pathlib import Path
from struct import pack
import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_code_header import _body, _fields, _header

ROOT = Path(__file__).resolve().parents[1]
ATOMS = {0: "int", 1: "decimal", 2: "quantity", 3: "bool", 6: "Name",
         7: "AccountId", 8: "AssetDefinitionId", 13: "bytes"}


def _vector(items):
    return pack("<Q", len(items)) + _fields(*items)


def _present(data):
    return b"\1" + _fields(data)


def _name(text):
    return _fields(text.encode("ascii"))


def _leaf(code):
    return pack("<IBI", 5, 4, code)


def _tuple(arity):
    return pack("<IBH", 1, 2, arity)


def _schema(nodes):
    return _fields(_vector(nodes))


def _args(fields):
    return _present(_fields(_vector([_fields(_name(n), _schema([_leaf(a)])) for n, a in fields])))


def _method(name="quote", args=(("amount", 2),), outputs=(2,), *, kind=1, pc=4,
            schema=None, display=None, result=None):
    params = _vector([_fields(_name(n), _name(ATOMS[a])) for n, a in args])
    if schema is None:
        schema = _args(args) if args else b"\0"
    if display is None:
        names = [ATOMS[a] for a in outputs]
        display = names[0] if len(names) == 1 else "(" + ", ".join(names) + ")"
    if result is None:
        nodes = [_leaf(a) for a in outputs]
        if len(nodes) > 1:
            nodes.insert(0, _tuple(len(nodes)))
        result = _present(_schema(nodes))
    return _fields(_name(name), pack("<I", kind), params, schema, _present(_name(display)), result,
                   *[b"X"] * 6, pack("<Q", pc))


def _file(*rows):
    header = _header(_body(_fields(*rows), len(rows)))
    raw = header + bytes(12)
    return f'⟨"child",{len(raw)},0x{raw[::-1].hex()},{len(header)}⟩'


def _check(lines):
    build_lean_modules("SoraSwap.CodeSignature")
    prelude = [
        "import SoraSwap.CodeSignature",
        "open SoraSwap.CodeSignature SoraSwap.CodeImage",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 2000000",
    ]
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                            cwd=ROOT / "formal", input="\n".join(prelude + lines) + "\n",
                            text=True, capture_output=True, timeout=90)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)


class CodeSignatureTest(unittest.TestCase):
    def test_ordinals_and_widths(self):
        raw = _file(_method("mutate", [(f"x{i}", i) for i in ATOMS], kind=0, pc=8),
                    _method("router_config", [], (8, 8, 0, 7, 13, 0)),
                    _method("all_types", [], tuple(ATOMS), pc=0))
        _check([
            f"def image : File := {raw}",
            'example : inspect image 0 = some ⟨"mutate",8,8,1,false⟩ := by decide +kernel',
            'example : inspect image 1 = some ⟨"router_config",4,0,6,true⟩ := by decide +kernel',
            'example : inspect image 2 = some ⟨"all_types",0,0,8,true⟩ := by decide +kernel',
            "example : inspect image 3 = none := by decide +kernel",
        ])

    def test_only_exact_flat_signatures(self):
        changed = [
            _method(kind=2), _method(kind=3), _method(pc=12),
            _method(schema=b"\0"), _method(args=(), schema=_args([])),
            _method(schema=_args([("other", 2)])), _method(schema=_args([("amount", 0)])),
            _method(schema=_args([("amount", 2), ("extra", 2)])),
            _method(args=[("repeat", 2), ("repeat", 2)]),
            _method(schema=_present(_fields(_vector([
                _fields(_name("amount"), _schema([_tuple(2), _leaf(2), _leaf(2)]))
            ])))),
            _method(display="int"), _method(result=b"\0"),
            _method(outputs=(0, 2), display="(quantity, int)"),
        ]
        for nodes in ([], [_leaf(4)], [_leaf(2), _leaf(2)], [_tuple(1), _leaf(2)],
                      [_tuple(2), _leaf(2)], [_tuple(2), _leaf(0), _leaf(2), _leaf(2)],
                      [_tuple(2), _tuple(2), _leaf(0), _leaf(2), _leaf(2)]):
            changed.append(_method(result=_present(_schema(nodes))))
        lines = []
        for i, row in enumerate(changed):
            lines.extend([
                f"def edited{i} : File := {_file(row)}",
                f"example : layout edited{i} = true ∧ inspect edited{i} 0 = none := by decide +kernel",
            ])
        _check(lines)


if __name__ == "__main__":
    unittest.main()
