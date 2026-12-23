/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RejectionBudget

/-! Standard-input adapter for synthetic complete rejection frames.
The public budget has already reserved the matching terminal. -/
open SoraSwap.RejectionBudget

private def answer (args : List Nat) : Option String := do
  let [network,rejected,origin,clean,actual,fallback,receiptBytes,maxRow,maxTotal,
    prior,later,lifecycle,ceiling] := args | none
  guard ([network,rejected,origin,clean,lifecycle].all (· ≤ 1))
  let b : Budget := ⟨maxRow,maxTotal,prior,later,ceiling⟩
  let z : Sizes := ⟨actual,fallback,receiptBytes⟩
  match select (network == 1) (rejected == 1) (origin == 1) (clean == 1) (lifecycle == 1) b z with
  | none => return "0"
  | some .full => return "1"
  | some .shortened => return "2"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let "row" :: fields := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected row")
    let some value := (fields.mapM String.toNat?).bind answer
      | throw (IO.userError "invalid rejection vector")
    IO.println value
