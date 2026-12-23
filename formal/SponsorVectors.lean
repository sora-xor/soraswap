/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorCases

/-! Offline comparison for two component charges under one global asset.
The selected policy and authority are fixed by the synthetic fixture. -/
open SoraSwap.SponsorCases

private def answer (args : List Nat) : Option String := do
  let [height,period,tx,block,program,person,floor,vault,bs,ps,us,gas,nexus] := args | none
  guard (period > 0)
  let (epoch,admitted,posted) := evaluate height ⟨period,tx,block,program,person,floor⟩
    (cell vault bs ps us) gas nexus
  return s!"{epoch} {admitted.toNat} {posted.toNat}"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let "row" :: fields := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected row")
    let some value := (fields.mapM String.toNat?).bind answer
      | throw (IO.userError "invalid sponsor vector")
    IO.println value
