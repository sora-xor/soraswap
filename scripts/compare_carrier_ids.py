#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Compare synthetic ordinary transaction bytes and identifiers without signing."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import check_call_frames as frames
import check_call_payload as calls


@dataclass(frozen=True)
class Vector:
    label: str
    root: str
    fields: list
    limits: tuple
    values: tuple[bytes, ...]

    def lean(self) -> str:
        fields = [f"{key}={value}" for key, value in self.fields]
        limits = [f"{kind},{calls.ids.asset(asset)[0]},{value},{scale}"
                  for kind, asset, value, scale in self.limits]
        return "\t".join([self.label, self.root, frames.target(self.root)[0],
                          "|".join(fields), "|".join(limits),
                          calls.NETWORK.hex(), calls.AUTHORITY.hex(), str(calls.CREATED),
                          str(calls.TTL), str(calls.GAS), *(x.hex() for x in self.values)]) + "\n"

    def native(self) -> str:
        return " ".join([self.label, *(x.hex() for x in self.values[2:])]) + "\n"


def fixtures() -> list[Vector]:
    roots = calls.signatures((calls.DEFAULT / "AssetSignatures.lean").read_text(encoding="utf-8"))
    calls.inventory(roots)
    calls.compare(roots, (calls.DEFAULT / "CallPayloadVectors.lean").read_text(encoding="utf-8"))

    def case(label, root, limits, maximum=False):
        fields, values = calls.example(root, roots[root], limits, maximum)
        return Vector(label, root, fields, limits, values)

    rows = [case(*entry) for entry in calls.CASES]
    limits = ((0, calls.ids.BASE, 2**511 - 1, 0), (1, calls.ids.SECOND, 1, 28))
    for root in sorted(roots):
        rows.extend([case("simple-" + root, root, ()), case("large-" + root, root, limits, True)])
    return rows


LEAN = r"""import SoraSwap.CarrierSamples
open SoraSwap

def fields (s : String) : Option (String × String) := do
  let [key,value] := s.splitOn "=" | none
  return (key,value)

def limit (s : String) : Option (Nat × String × Nat × Nat) := do
  let [tag,asset,amount,scale] := s.splitOn "," | none
  return (← tag.toNat?,asset,← amount.toNat?,← scale.toNat?)

def parts (s : String) := if s.isEmpty then [] else s.splitOn "|"

def runCase (line : String) : Option String := do
  let [name,root,address,args,limits,net,who,created,ttl,gas,fee,metadata,raw,message,id] :=
    line.splitOn "\t" | none
  let some [n,w,f,m,b,s,i] := [net,who,fee,metadata,raw,message,id].mapM
    (fun x => SigningKeys.Projection.decode x.toList) | none
  let ok := CarrierSamples.live 369 root (← (parts args).mapM fields)
    address n w (← created.toNat?) (← ttl.toNat?) (← gas.toNat?)
    (← (parts limits).mapM limit) f m b s i
  if ok then some name else none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let row ← input.getLine
    if row.isEmpty then break
    let some label := runCase row.trimAscii.toString
      | throw (IO.userError ("failed fixture " ++ (row.splitOn "\t").headD "unknown"))
    IO.println ("matched " ++ label)
"""


def verify(rows: list[Vector], output: str, native: bool) -> None:
    expected = ["matched " + v.label for v in rows]
    if native:
        expected.append(f"Matched {len(rows)} unsigned transactions")
    if output.splitlines() != expected:
        raise ValueError("unexpected carrier comparison results or order")


def compare(rows: list[Vector], oracle: Path | None) -> None:
    with TemporaryDirectory(prefix="carrier-ids-") as scratch:
        path = Path(scratch) / "CarrierIds.lean"
        path.write_text(LEAN, encoding="utf-8")
        out = subprocess.check_output(
            ["lake", "env", "lean", "-s262144", "-DwarningAsError=true", "-DautoImplicit=false",
             "--run", str(path)], input="".join(v.lean() for v in rows), text=True,
            cwd=calls.DEFAULT.parent)
    verify(rows, out, False)
    if oracle is not None:
        out = subprocess.check_output([str(oracle.resolve(strict=True))],
                                      input="".join(v.native() for v in rows), text=True)
        verify(rows, out, True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, help="compiled carrier_id_oracle.rs")
    args = parser.parse_args()
    rows = fixtures()
    try:
        compare(rows, args.oracle)
    except subprocess.CalledProcessError as exc:
        parser.exit(1, f"carrier comparison failed\n{exc.stdout or ''}")
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    target = "Lean and Iroha" if args.oracle else "Lean"
    print(f"Checked {len(rows)} unsigned payloads and both transaction hashes in {target}.")


if __name__ == "__main__":
    main()
