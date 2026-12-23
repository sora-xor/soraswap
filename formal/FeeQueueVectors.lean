/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueStore

/-! Synthetic reservation commands. Keys vary independently within
each map. The transaction identifier is a rank in the original order. -/
open SoraSwap.QueueRows
open SoraSwap.QueueStore

private def key (family index : Nat) : Option Resource := do
  guard (index < 256)
  match family with
  | 0 => return .authority [1] index
  | 1 => return .vault [index.toUInt8] [1]
  | 2 => return .window [1] [1] (.block index)
  | 3 => return .lease [index.toUInt8]
  | _ => none

private def hold (fields : List Nat) : Option (Nat × Quote) := do
  let i :: n :: values := fields | none
  guard (i < 256 && values.length == 4 * n)
  let mut rest := values
  let mut charges : Hold := []
  let mut limits : Hold := []
  for _ in [:n] do
    let family :: index :: q :: limit :: tail := rest | none
    let k ← key family index
    guard ((charges.lookup k).isNone && SoraSwap.FeeDecimal.fits q && SoraSwap.FeeDecimal.fits limit)
    charges := (k,q) :: charges
    limits := (k,limit) :: limits
    rest := tail
  return (i,⟨charges.reverse,cost limits⟩)

private def command (s : Store) (fields : List String) : Option (Store × String) := do
  match fields with
  | ["reset"] => return (empty,"ok")
  | ["drop",raw] =>
    let i ← raw.toNat?
    guard (i < 256)
    return (release s i,"ok")
  | "hold" :: raw =>
    let (i,q) ← (raw.mapM String.toNat?).bind hold
    match reserve s i q with
    | some u => return (u,"ok")
    | none => return (s,"no")
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let mut s := empty
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (u,msg) := command s (line.trimAscii.toString.splitOn " ")
      | throw (IO.userError "invalid queue command")
    s := u
    IO.println msg
