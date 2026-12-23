#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare V1 private input records with the built Lean encoder and decoder.

Only public numeric fixtures are read. Reconstruct the outer Norito bytes in
Python and check them against a digest from Rust. The source pins cover
selected layout decisions, not the full codec, compiler or VM execution.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_numeric_frame as numeric
from check_argument_source import one

FORMAL = Path(__file__).resolve().parents[1] / "formal"
CASES = (("int_one", 1, None), ("int_minus_one", -1, None), *numeric.CASES)
KINDS = ("int", "decimal", "quantity")
SCHEMA = sha256(b"norito:v1:type-name\0iroha.kotodama.PrivateInputRecordV1").digest()[:16]

# SHA-256 over concatenated ivm::private_input::encode_record outputs in
# CASES order. Each input is PrivateInputRecordV1::new(kind, numeric_frame).
RUST_RECORDS = "05322e6314701afd48c519045fa4e0fe74e7fba344e03823a2bf36a5655793bc"
REVIEWED = {
    "record": "2c4eaeab87b3bd88fe4d2def11940454748c73651b03f3495a6e1259d974e094",
    "canonical": "4fcce4a3fee51d73ea6c43aaa59310153b16eeb59666e793f83aeafdedf8cd63",
    "layout": "ee9fee54c87bd28e171031deee81e8605f89ef5480f52f63d66753cf3a5c3442",
    "host": "0e084d32ea8704d73531467eb48f8435f983bb9a4ad3a06d369184f5f5a04e3a",
}


def sources(iroha: Path) -> dict[str, str]:
    files = {"record": "ivm_abi/src/private_input", "host": "ivm/src/private_input",
             "norito": "norito/src/lib", "core": "norito/src/core"}
    return {k: (iroha / f"crates/{p}.rs").read_text(encoding="utf-8") for k, p in files.items()}


def reviewed(src: dict[str, str]) -> dict[str, str]:
    def functions(key: str, names: str) -> str:
        return "\n".join(one(src[key], rf"^(?:pub(?:\(crate\))? )?(?:const )?fn {name}[<(].*?^\}}$")
                         for name in names.split())

    record, core = src["record"], src["core"]
    return {
        "record": "\n".join([
            one(record, r"^pub const PRIVATE_INPUT_RECORD_NAME_V1: .*?"
                        r"^pub const MAX_PRIVATE_INPUT_RECORD_BYTES_V1: [^\n]+;$"),
            one(record, r"^#\[derive\(Clone, Copy,[^\n]+\n#\[norito_schema\(name = [^\n]+\n"
                        r"pub enum PrivateInputKindV1 \{.*?^impl PrivateInputKindV1 \{.*?^\}$"),
            one(record, r"^#\[derive\(Clone, Debug,[^\n]+\n#\[norito_schema\(\n.*?"
                        r"^pub struct PrivateInputRecordV1 \{.*?^\}$"),
        ]),
        "canonical": functions("norito", "encode_canonical encode_canonical_with_prefix decode_canonical "
                               "decode_canonical_with_limits decode_canonical_with_limits_into_slot "
                               "decode_canonical_with_scopes_into_slot verify_exact_frame_with_layout_code"),
        "layout": "\n".join([
            one(core, r"^    pub const COMPACT_LEN: [^\n]+;$"),
            functions("core", "default_encode_flags to_bytes_in_with_prefix write_enum_tag write_seq_len "
                      "write_len_with_flags write_framed_payload write_len_prefixed write_byte_slice "
                      "write_varint_len encode_varint"),
            one(core, r"^    pub\(crate\) fn for_layout_code\(.*?^    \}$"),
            one(core, r"^impl SerializePayload for &\[u8\] \{.*?^\}$"),
            one(core, r"^impl<T: SerializePayload> SerializePayload for Vec<T> \{.*?^\}$"),
        ]),
        "host": functions("host", "canonical_record_bytes encode_record validate_frame decode_record"),
    }


def check_sources(src: dict[str, str]) -> None:
    actual = {k: sha256(v.encode()).hexdigest() for k, v in reviewed(src).items()}
    if actual != REVIEWED:
        changed = sorted(k for k in actual.keys() | REVIEWED.keys() if actual.get(k) != REVIEWED.get(k))
        raise ValueError(f"review private input sources for {', '.join(changed)}")


def wrap(tag: int, frame: bytes) -> bytes:
    # Compact field sizes use one byte here. Enum discriminants and the
    # Vec<u8> element count remain fixed-width in the minor-0 layout.
    n = len(frame)
    if n + 8 >= 128:
        raise ValueError("expected a one-byte field size")
    body = b"\x04" + tag.to_bytes(4, "little") + bytes([n + 8]) + n.to_bytes(8, "little") + frame
    return (b"NRT0\0\0" + SCHEMA + b"\0" + len(body).to_bytes(8, "little")
            + numeric.crc64(body).to_bytes(8, "little") + b"\x02" + body)


def vectors() -> list[tuple[int, int, int, bytes]]:
    rows = []
    for name, m, scale in CASES:
        case = numeric.vector(name, m, scale)
        tag = KINDS.index(case["kind"])
        rows.append((tag, m, scale or 0, wrap(tag, bytes.fromhex(case["frame_hex"]))))
    if sha256(b"".join(row[3] for row in rows)).hexdigest() != RUST_RECORDS:
        raise ValueError("private records differ from the Rust fixtures")
    return rows


def refusals(tag: int, raw: bytes) -> tuple[bytes, ...]:
    # Recompute the outer checksum for wrong-kind and damaged inner frames.
    frame = raw[54:]
    return (raw[:-1], raw + b"\0", raw[:39] + b"\0" + raw[40:],
            wrap((tag + 1) % 3, frame), wrap(tag, frame[:-1] + bytes([frame[-1] ^ 1])))


LEAN = r"""
import SoraSwap.CodeC10InputRecord
open SoraSwap
open NumericScalar (Scalar Kind)

def kind : String → Option Kind
  | "0" => some .integer
  | "1" => some .decimal
  | "2" => some .quantity
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let id::tag::value::scale::data := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "missing record fields")
    let some ns := data.mapM String.toNat? | throw (IO.userError "invalid byte")
    let raw := ns.map Nat.toUInt8
    if tag == "-" then
      if (CodeC10InputRecord.decode raw).isSome then throw (IO.userError s!"accepted {id}")
    else
      let some k := kind tag | throw (IO.userError "invalid kind")
      let some m := value.toInt? | throw (IO.userError "invalid mantissa")
      let some s := scale.toNat? | throw (IO.userError "invalid scale")
      let x : Scalar := ⟨k,m,s⟩
      unless CodeC10InputRecord.encode x = raw do throw (IO.userError s!"encoding {id}")
      unless CodeC10InputRecord.decode raw = some x do throw (IO.userError s!"decoding {id}")
    IO.println id
"""


def compare(formal: Path) -> tuple[int, int]:
    lines = []
    rows = vectors()
    for (name, _, _), (tag, m, scale, raw) in zip(CASES, rows, strict=True):
        lines.append(f"{name} {tag} {m} {scale} " + " ".join(map(str, raw)))
        for j, bad in enumerate(refusals(tag, raw)):
            lines.append(f"{name}-{j} - 0 0 " + " ".join(map(str, bad)))
    with TemporaryDirectory(prefix="private-records-") as tmp:
        source = Path(tmp) / "Records.lean"
        source.write_text(LEAN, encoding="utf-8")
        out = subprocess.check_output(
            ["lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "--run", str(source)],
            cwd=formal, input="\n".join(lines) + "\n", text=True)
    if out.splitlines() != [line.split(" ", 1)[0] for line in lines]:
        raise ValueError("incomplete or unexpected private record results")
    return len(rows), len(lines) - len(rows)


def check(iroha: Path, formal: Path = FORMAL) -> tuple[int, int]:
    check_sources(sources(iroha))
    numeric.check(numeric.sources(iroha))
    numeric.compare(json.loads((iroha / numeric.GOLDEN).read_text(encoding="utf-8")),
                    (formal / "SoraSwap/NumericVectors.lean").read_text(encoding="utf-8"))
    return compare(formal)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--formal", type=Path, default=FORMAL, help="built Lean project directory")
    args = parser.parse_args()
    try:
        valid, invalid = check(args.iroha, args.formal)
    except subprocess.CalledProcessError as exc:
        parser.exit(1, f"{exc}\n{exc.stdout or ''}")
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"Checked {valid} canonical private input records and {invalid} refusals against Lean.")


if __name__ == "__main__":
    main()
