/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentExecution
import SoraSwap.EscrowJournal

/-! The ordered payments decoded from the image are exactly the
nonzero legs of the router order. The owner's own delivery is omitted. -/
namespace SoraSwap.CodeIntentPlan
open CodeIntentSelect (Frame stored select delivery cost exactAt)
open CodeIntentDecode (expected settlement)
open CodeIntentExecution (Proposal resolve preview opening closing packet)
open CodeIntentGuards (asset account quantity)
open CodeIntentSpec (fee net)
open CodePolicy (Loaded)
open Escrow (Row)
open EscrowJournal (leg)

variable {n : Nat}

def create (f : Frame n) : Option (Proposal n) :=
  if f.row.isNone ∧ f.asset ≠ f.output ∧ 0 < f.qty ∧ 0 < f.minimum ∧ 0 ≤ f.bps ∧
      f.bps ≤ 10000 ∧ f.slot ≤ f.deadline ∧ 0 ≤ f.nonce ∧ (f.market f.asset).isSome ∧
      exactAt f.market f.asset f.qty ∧ f.caller ≠ f.custody then
    some (opening f [⟨f.asset,.transfer f.caller f.custody f.qty⟩])
  else none

def cancel (f : Frame n) :=
  f.row.bind fun r =>
    if r.result.isNone ∧ r.terms.owner = f.caller ∧
        (r.terms.amount = 0 ∨ f.caller ≠ f.custody) then
      some (closing f r .cancelled (leg r.terms.asset f.custody f.caller r.terms.amount))
    else none

def payments (f : Frame n) (r : Row n) :=
  let q := cost f.market r
  leg (stored r).output f.caller r.terms.owner
    (if f.caller = r.terms.owner then 0 else f.amountOut) ++
  leg r.terms.asset f.custody f.caller (r.terms.amount - q) ++
  leg r.terms.asset f.custody f.fees q

def fill (f : Frame n) :=
  f.row.bind fun r =>
    let q := cost f.market r
    let a := r.terms.asset
    let b := (stored r).output
    if r.result.isNone ∧ (stored r).minimum ≤ f.amountOut ∧ f.slot ≤ r.terms.expiry ∧
        f.caller ≠ f.custody ∧ (f.market a).isSome ∧ exactAt f.market a r.terms.amount ∧
        (f.market b).isSome ∧ exactAt f.market b f.amountOut ∧
        (q = 0 ∨ f.fees ≠ f.custody) then
      some (closing f r (.filled f.amountOut q) (payments f r))
    else none

def plan (f : Frame n) :=
  match f.method with
  | .create => create f
  | .cancel => cancel f
  | .fill => fill f
  | _ => none

set_option maxHeartbeats 600000

theorem opened (f : Frame n) :
    (expected (.create (CodeIntentSelect.create f))).bind (resolve f) = create f := by
  cases row : f.row <;> simp only [CodeIntentSelect.create,create,row,Option.isNone_none,
    Option.isNone_some,Option.isSome_none,Option.isSome_some]
  all_goals repeat' first | rfl | split | contradiction
  all_goals by_cases who : f.caller = f.custody <;> simp [who,expected,resolve,packet,asset,
    quantity,account] <;> grind

theorem cancelled (f : Frame n) :
    (expected (CodeIntentSelect.cancel f)).bind (resolve f) = cancel f := by
  cases row : f.row with
  | none => simp [CodeIntentSelect.cancel,cancel,row,expected]
  | some r =>
    cases status : r.result <;>
      simp [row,status,CodeIntentSelect.cancel,CodeIntentSelect.leg,cancel,leg]
    all_goals repeat' first | rfl | split | contradiction
    all_goals simp [expected,resolve,packet,account,asset,quantity,row] <;> grind

private theorem settled (f : Frame n) (r : Row n) (d e : Bool) (row : f.row = some r) :
    (expected (.fill (.settle d e (delivery f.caller r.terms.owner f.amountOut)
      (decide (0 < r.terms.amount - cost f.market r))
      (CodeIntentSelect.leg f.custody f.fees (cost f.market r))))).bind (resolve f) =
    if cost f.market r = 0 ∨ f.fees ≠ f.custody then
      some (closing f r (.filled f.amountOut (cost f.market r)) (payments f r))
    else none := by
  have first :
      (if delivery f.caller r.terms.owner f.amountOut = .paid then
        [(.authority,.field 10,.field 4,.amountOut)] else [] : List CodeIntentDecode.Transfer).mapM
          (packet f) = some (leg (stored r).output f.caller r.terms.owner
            (if f.caller = r.terms.owner then 0 else f.amountOut)) := by
    by_cases self : f.caller = r.terms.owner <;> by_cases zero : f.amountOut = 0 <;>
      simp [delivery,self,zero,packet,account,asset,quantity,leg,row]
  have second :
      (if decide (0 < r.terms.amount - cost f.market r) then
        [(.field 15,.authority,.field 2,net d)] else [] : List CodeIntentDecode.Transfer).mapM
          (packet f) = some (leg r.terms.asset f.custody f.caller
            (r.terms.amount - cost f.market r)) := by
    by_cases paid : r.terms.amount - cost f.market r = 0 <;>
      simp [leg,packet,asset,account,quantity,net,row,Nat.pos_iff_ne_zero,paid]
  rw [expected]
  split
  · rename_i self
    unfold CodeIntentSelect.leg at self
    split at self
    · contradiction
    split at self
    · rename_i nz same; simp [same,nz]
    contradiction
  simp only [Option.bind_some,resolve,settlement,List.mapM_append,first,second]
  by_cases zero : cost f.market r = 0
  · simp [CodeIntentSelect.leg,zero,leg,payments,row]
  by_cases same : f.fees = f.custody
  · rename_i noSelf
    simp [CodeIntentSelect.leg,same,zero] at noSelf
  simp [CodeIntentSelect.leg,same,zero,row,payments,leg,packet,account,asset,quantity,fee]

theorem filled (f : Frame n) :
    (expected (CodeIntentSelect.fill f)).bind (resolve f) = fill f := by
  cases row : f.row with
  | none => simp [CodeIntentSelect.fill,fill,row,expected]
  | some r =>
    cases status : r.result <;> simp only [CodeIntentSelect.fill,fill,row,status,Option.bind_some,
      Option.isSome_some,Option.isSome_none,Option.isNone_some,Option.isNone_none]
    all_goals repeat' first | rfl | rw [settled _ _ _ _ row] | split | contradiction
    all_goals grind

theorem proposed {x : Loaded} (ok : CodeIntentImage.Checked x) (f : Frame n) :
    preview x.file f = plan f := by
  rw [CodeIntentExecution.previewed ok]
  cases h : f.method <;> simp only [plan,select,h]
  case create => exact opened f
  case cancel => exact cancelled f
  case fill => exact filled f
  all_goals rfl

end SoraSwap.CodeIntentPlan
