/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateLayout
import SoraSwap.ArgumentHash

/-! Recompute durable schema digests for the deployed names selected by
    scripts/state_layout.py. This executable reads no stored values. -/
open SoraSwap

def main (owners : List String) : IO Unit := do
  for owner in owners do
    for f in StateLayout.fields owner do
      let k := (f.key.map fun kind =>
        ArgumentHash.hex (StateRecord.Shape.scalar kind).digest.val).getD "-"
      IO.println s!"{owner} {f.name} {k} {ArgumentHash.hex f.shape.digest.val}"
