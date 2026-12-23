/- SPDX-License-Identifier: Apache-2.0 -/
import C10HubStateTree
import SoraSwap.CodeC10VaultAudit
import SoraSwap.VaultBatchExamples

/-!
Runtime checks over four synthetic directory stores. Both registered
vaults read the same underlying count. The active vault uses the default
asynchronous delay, so the first redemption waits one block.
-/
namespace VaultExamples
open SoraSwap
open CodeC10Cells (Claim)
open CodeC10VaultBook (Names claims)
open CodeC10VaultAudit (Evidence inspect)
open CodeVaultDirectory (Directory)
open StatePrincipals (codec)
open StatePoint (Store Proof commitment)
open HubTree (account asset Row tree)
open VaultBatchExamples (registry start funded pending paid policy withResolver)
open VaultPostedExamples (unit fund burn pay)
open PostedHistory (batch)

def names : Names 3 2 :=
  ⟨fun i => account (17 + i.val.toUInt8),fun a => asset a.toUInt8,fun i => i.val⟩

def directory : PostedHistory.Policy 3 := withResolver {policy.resolve with
    account := fun s =>
      if s = names.account 0 then some 0 else if s = names.account 1 then some 1 else
      if s = names.account 2 then some 2 else policy.resolve.account s
    asset := fun s =>
      if s = names.asset 10 then some 10 else if s = names.asset 20 then some 20 else
      if s = names.asset 30 then some 30 else policy.resolve.asset s}

def cell (h : Claim) : Option (List Row) := do
  let q := h.query
  let path ← CodeC10Cells.addressOf codec registry.address q
  if h.expected = q.fallback then return []
  let some v := h.expected | none
  guard (q.slot.field.shape = .scalar v.kind)
  let wire ← MixedAtom.encode codec.profile codec.network (NumericRecord.atom v)
  let raw := StateRecord.pack q.slot.field.shape.digest [wire]
  guard (StateCell.project codec q.slot raw = some v)
  return [⟨path,StateRoot.key path,raw⟩]

structure Capture where
  db : Store
  book : List Proof

def capture (s : Directory 3 1 2) : Option Capture := do
  let data := claims names registry s
  let rows ← data.mapM cell
  let leaves := rows.flatten.eraseDupsBy fun a b => a.path == b.path
  let sorted := leaves.mergeSort fun a b => (compare a.digest.val b.digest.val).isLE
  let db : Store := some (← tree leaves.length 0 sorted)
  let paths := CodeC10Cells.paths codec registry.address data
  return ⟨db,paths.map fun path => StateOpening.prove path db⟩

def evidence (height : Nat) (a b : Capture) : Evidence :=
  ⟨height,commitment b.db,a.book,b.book⟩

open Lean in
run_elab do
  let some a := capture start | throwError "initial vault store"
  let some b := capture funded | throwError "deposit store"
  let some c := capture pending | throwError "burn store"
  let some d := capture paid | throwError "payout store"
  let x := evidence 5 a b
  let y := evidence 6 b c
  let z := evidence 7 c d
  let deposit := inspect names registry start codec directory (batch fund)
  let request := inspect names registry funded codec directory (batch burn)
  let claim := inspect names registry pending codec directory (batch pay)
  unless (deposit (commitment a.db) x).isSome do throwError "deposit rejected"
  unless (request x.root y).isSome do throwError "burn rejected"
  unless (claim y.root z).isSome do throwError "payout rejected"
  unless [a,b,c,d].map (fun s => (StatePoint.size s.db,s.book.length)) =
      [(22,30),(22,30),(28,31),(28,31)] do
    throwError "unexpected count of present or absent cells"
  let counter :: index :: empty :: tail := c.book | throwError "missing request directory"
  unless index.answer.result.isSome && empty.answer.result.isNone do
    throwError "expected one occupied request index followed by an empty slot"
  if (deposit x.root x).isSome then throwError "wrong initial root"
  if (request x.root {y with prior := b.book.reverse}).isSome then
    throwError "reordered vault openings"
  if (claim y.root {z with prior := counter :: index :: tail}).isSome then
    throwError "missing absence proof for next request index"
  if (claim y.root {z with prior := counter :: index :: index :: tail}).isSome then
    throwError "repeated opening instead of empty request index"
  if (request x.root {y with height := 7}).isSome then
    throwError "request height inconsistent with committed maturity"
  if (claim y.root {z with height := 6}).isSome then throwError "premature payout"
  if (claim y.root {z with after := c.book, root := y.root}).isSome then
    throwError "payout with no change to committed liabilities"

  -- Rebuild valid point proofs for incorrect records. Each altered
  -- tree uses its own root, so rejection tests the expected values.
  let extra := fun (p : Nat) => if p = 2 then (some 0 : Option (Fin 1)) else pending.index.byIndex p
  let bad : List (String × Directory 3 1 2) := [
    ("duplicate index", {pending with index := {pending.index with byIndex := extra}}),
    ("wrong request vault", {pending with rows := fun _ => some (1,⟨0,unit,7⟩)}),
    ("wrong request owner", {pending with rows := fun _ => some (0,⟨2,unit,7⟩)}),
    ("incorrect pending amount", {pending with totals := fun k =>
      if k = 0 then {pending.totals k with pending := 2 * unit} else pending.totals k})]
  for (label,state) in bad do
    let some wrong := capture state | throwError m!"cannot construct test store for {label}"
    let root := commitment wrong.db
    unless root ≠ y.root ∧ wrong.book.map Proof.path = c.book.map Proof.path ∧
        StateJournal.verified root wrong.book = true do
      throwError m!"invalid test openings for {label}"
    if (claim root {z with prior := wrong.book}).isSome then throwError m!"accepted {label}"
  let count := a.book.length + b.book.length + c.book.length + d.book.length
  logInfo m!"Checked three vault payments and {count} openings across four committed directories"

end VaultExamples
