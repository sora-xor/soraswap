/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueClock

/-! Offline observations of one State writer or a pair of generation reads.
The Rust adapter maps a refused begin to an absent active generation. -/
open SoraSwap.QueueClock

private def generation (field : String) : Option Nat := do
  let n ← field.toNat?
  guard (n < modulus)
  return n

private def evaluate (fields : List String) : Option String := do
  match fields with
  | ["pair",a,b] =>
    return if stable (← generation a) (← generation b) then "1" else "0"
  | ["write",a] =>
    let before ← generation a
    match beginWrite before with
    | none => return s!"none {before}"
    | some active => return s!"{active} {active + 1}"
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := evaluate (line.trimAscii.toString.splitOn " ")
      | throw (IO.userError "invalid clock vector")
    IO.println result
