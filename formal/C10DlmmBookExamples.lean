/- SPDX-License-Identifier: Apache-2.0 -/
import C10HubStateTree
import SoraSwap.CodeC10DlmmSequence
import SoraSwap.DlmmVerifyExamples

/-! Runtime checks over synthetic trees. Use the same committed bytes
for the position check and the pool accounting check on each boundary. -/
namespace DlmmBookExamples
open SoraSwap
open CodeC10Cells (Claim)
open CodeC10DlmmSequence (Bundle verify)
open StatePrincipals (codec)
open StateRoot (Bytes key)
open StatePoint (Store Proof commitment)
open AssetValues (Value)
open HubTree (account asset Row tree)
open LiquidityPostedExamples (manager policy start funded traded paid)
open StateRecord (Shape)

def names : CodeC10DlmmLayout.Names := ⟨asset 10,asset 11,account 18,account 19⟩

def directory : PostedHistory.Policy 3 := {policy with resolve := {policy.resolve with
    account := fun s =>
      if s = names.vault then some 1 else if s = names.executor then some 2 else
      if s = account 17 then some 0 else policy.resolve.account s
    asset := fun s =>
      if s = names.base then some 10 else if s = names.quote then some 11 else policy.resolve.asset s
    storage := {policy.resolve.storage with scale := fun a => if a = 10 then 2 else 1}}}

def rows := DlmmVerifyExamples.observations.map fun o => {o with policy := directory}

def addr := manager.pool.poolAddress

def encode (shape : Shape) (vs : List Value) : Option Bytes := do
  guard (vs.map Value.kind = shape.fields.map Prod.snd)
  let fields ← vs.mapM fun v => MixedAtom.encode codec.profile codec.network (NumericRecord.atom v)
  return StateRecord.pack shape.digest fields

def makeRow (path : Bytes) (raw : Bytes) : Row := ⟨path,key path,raw⟩

def cell (data : List Claim) (h : Claim) : Option (List Row) := do
  let q := h.query
  let path ← CodeC10Cells.addressOf codec addr q
  match q.slot.field.shape with
  | .scalar kind =>
    if h.expected = q.fallback then return []
    let some v := h.expected | none
    return [makeRow path (← encode (.scalar kind) [v])]
  | .pot =>
    if q.slot.index ≠ 0 then return []
    let some amount := h.expected | none
    let sibling ← data.find? fun i => decide (i.query.slot.field = q.slot.field ∧
      i.query.key = q.key ∧ i.query.slot.index = 1)
    let some growth := sibling.expected | none
    return [makeRow path (← encode .pot [amount,growth])]
  | .position => none

def position (s : LiquidityPosted.State 3) (path : Bytes) : Option (List Row) := do
  let some b := LiquidityHistory.lookup s.now 5 true 0 | return []
  let some q := LiquidityHistory.lookup s.now 5 false 0 | none
  return [makeRow path (← encode .position (DlmmPosition.values (account 17) 5 b q))]

structure Capture where
  db : Store
  book : List Proof
  lp : Proof

def capture (s : LiquidityPosted.State 3) : Option Capture := do
  let data := CodeC10DlmmBook.claims manager s names
  let physical ← data.mapM (cell data)
  let path ← CodeC10DlmmSlot.key codec addr "position"
  let lp ← position s path
  let leaves := (lp ++ physical.flatten).eraseDupsBy (fun a b => a.path == b.path)
  let sorted := leaves.mergeSort fun a b => (compare a.digest.val b.digest.val).isLE
  let db : Store := some (← tree leaves.length 0 sorted)
  let paths := CodeC10Cells.paths codec addr data
  return ⟨db,paths.map (fun key => StateOpening.prove key db),StateOpening.prove path db⟩


open Lean in
run_elab do
  let some a := capture start | throwError "initial capture"
  let some b := capture funded | throwError "funded capture"
  let some c := capture traded | throwError "traded capture"
  let some d := capture paid | throwError "final capture"
  let root := commitment a.db
  let es : List CodeC10DlmmWitness.Evidence :=
    [(commitment b.db,some ⟨a.lp,b.lp⟩),(commitment c.db,none),(commitment d.db,some ⟨c.lp,d.lp⟩)]
  let bs : List Bundle :=
    [⟨a.book,b.book,[],[b.lp]⟩,⟨b.book,c.book,[b.lp],[c.lp]⟩,⟨c.book,d.book,[c.lp],[d.lp]⟩]
  let ks := [codec,codec,codec]
  unless CodeC10DlmmWitness.replay manager start root es ks rows do throwError "positions"
  unless verify names manager start root es bs ks rows do throwError "pool"
  if verify names manager start (commitment b.db) es bs ks rows then throwError "wrong root"
  if verify names manager start root es (⟨a.book,c.book,[],[b.lp]⟩ :: bs.drop 1) ks rows then
    throwError "out-of-order pool"
  if verify names manager start root es (⟨a.book.drop 1,b.book,[],[b.lp]⟩ :: bs.drop 1) ks rows then
    throwError "incomplete pool"
  if verify names manager start root es (bs.take 2) ks rows then throwError "short history"
  if CodeC10DlmmRoster.check codec directory manager paid (commitment d.db) [] then
    throwError "retired position missing"
  if CodeC10DlmmRoster.check codec directory manager traded (commitment c.db) [b.lp] then
    throwError "stale swap position opening"
  if CodeC10DlmmRoster.check codec directory manager traded (commitment c.db) [c.lp,c.lp] then
    throwError "duplicate swap position"
  if CodeC10DlmmSequence.screen [⟨[],[],[],[d.lp]⟩] d.lp.path then
    throwError "roster path exposed"
  let missing : List CodeC10DlmmWitness.Evidence := (commitment b.db,none) :: es.drop 1
  if CodeC10DlmmWitness.replay manager start root missing ks rows then
    throwError "missing position"
  let other := {directory with resolve := {directory.resolve with
    storage := {directory.resolve.storage with scale := fun _ => 1}}}
  if CodeC10DlmmBook.check codec other manager start names root a.book then
    throwError "wrong decimal scale"
  let opening :: _ := a.book | throwError "no pool paths"
  if CodeC10DlmmSequence.screen [⟨[opening],[],[],[]⟩] opening.path then
    throwError "path exposed"
  let count := a.book.length + b.book.length + c.book.length + d.book.length
  logInfo m!"Checked {bs.length} steps and {count} pool openings across four stores with all positions"

end DlmmBookExamples
