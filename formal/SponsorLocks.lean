/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorLocks

/-! Offline withdrawal lock comparison. Query program 2, asset 1.
Each allocation gets its own usage key. A malformed allocation or
usage cell is a test input distinct from an invalid fixture format. -/
open SoraSwap.SponsorLocks
open SoraSwap.SigningFiles (Bytes)

private def usage : Nat → Read
  | 0 => .bad
  | 1 => .missing
  | n + 2 => .quantity n

private def answer (args : List Nat) : Option String := do
  let height :: count :: fields := args | none
  guard (count ≤ 256 && fields.length == count * 7)
  let mut entries : Rows := []
  let mut records : List (Bytes × (Read × Read)) := []
  let mut rest := fields
  for i in [:count] do
    let valid :: program :: asset :: expiry :: allocation :: executed :: settled :: tail := rest
      | none
    guard (valid ≤ 1 && program ≤ 255 && asset ≤ 255)
    let id := [i.toUInt8]
    let r : Row := ⟨[program.toUInt8],[asset.toUInt8],expiry,id,allocation⟩
    entries := (if valid == 1 then some r else none) :: entries
    records := (id,usage executed,usage settled) :: records
    rest := tail
  let read := fun key => (records.lookup key).getD (.bad,.bad)
  let slots : Usage := ⟨fun k => (read k).1,fun k => (read k).2⟩
  return match locked ⟨[2],[1],height⟩ slots entries.reverse with
    | some n => toString n
    | none => "error"

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let "row" :: fields := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected row")
    let some value := (fields.mapM String.toNat?).bind answer
      | throw (IO.userError "invalid withdrawal fixture")
    IO.println value
