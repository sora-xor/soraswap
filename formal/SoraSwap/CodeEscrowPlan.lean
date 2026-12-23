/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowDecode

/-! The ledger proposal is determined by the selected record and
the authenticated actor. Transfer direction and amount come from
decoding the packet and ordered writes of the instruction trace. -/
namespace SoraSwap.CodeEscrowPlan
open CodeEscrowSelect (Frame select stored leg)
open CodeEscrowDecode (Proposal expected resolve preview packet asset quantity closing)
open CodePolicy (Loaded)
open Escrow (Row Outcome)
open Ledger (Op)

variable {n : Nat}

def opening (f : Frame n) : Option (Proposal n) :=
  if f.row.isNone ∧ f.qty > 0 ∧ (f.expiry = 0 ∨ f.expiry ≥ f.slot) ∧
      f.code > 0 ∧ f.caller ≠ f.custody then
    some ⟨some ⟨f.asset,.transfer f.caller f.custody f.qty⟩,
      ⟨⟨f.caller,f.asset,f.qty,f.expiry.toNat,.escrow f.taker f.code.toNat⟩,f.slot,none⟩,none⟩
  else none

def release (f : Frame n) (r : Row n) (dst : Fin n) (m : Outcome) :=
  if r.terms.amount = 0 then some (closing f r m none)
  else if dst = f.custody then none
  else some (closing f r m (some ⟨r.terms.asset,.transfer f.custody dst r.terms.amount⟩))

def take (f : Frame n) (b : Bool) (code : Int) :=
  f.row.bind fun r =>
    if r.result.isNone ∧ (stored r).2 = code ∧
        (r.terms.expiry = 0 ∨ f.slot ≤ r.terms.expiry) ∧ (b ∨ (stored r).1 = f.caller) then
      release f r (stored r).1 (.accepted (stored r).2 b)
    else none

def cancel (f : Frame n) :=
  f.row.bind fun r =>
    if r.result.isNone ∧ r.terms.owner = f.caller then release f r r.terms.owner .cancelled
    else none

def refund (f : Frame n) :=
  f.row.bind fun r =>
    if r.result.isNone ∧ 0 < r.terms.expiry ∧ r.terms.expiry < f.slot then
      release f r r.terms.owner .refunded
    else none

def plan (f : Frame n) :=
  match f.method with
  | .create => opening f
  | .accept => take f false f.code
  | .trigger => if f.eventId.isSome then f.eventCode.bind (take f true) else none
  | .cancel => cancel f
  | .refund => refund f
  | _ => none

theorem opened (f : Frame n) :
    (expected (.create (CodeEscrowSelect.create f))).bind (resolve f) = opening f := by
  cases row : f.row <;> simp only [CodeEscrowSelect.create,opening,row,Option.isNone_none,Option.isNone_some,Option.isSome_none,Option.isSome_some]
  all_goals repeat' first | rfl | split | contradiction | omega
  all_goals grind

set_option maxHeartbeats 2000000

theorem accepted (f : Frame n) (b : Bool) (code : Int) :
    (expected (CodeEscrowSelect.take f b code)).bind (resolve f) = take f b code := by
  cases row : f.row with
  | none => simp [CodeEscrowSelect.take,take,row,expected]
  | some r =>
    cases status : r.result <;> cases b <;>
      simp [CodeEscrowSelect.take,leg,take,release,row,status]
    all_goals repeat' first | rfl | split | contradiction | omega
    all_goals simp [expected,CodeEscrowDecode.exit,resolve,packet,CodeEscrowGuards.account,
      asset,quantity,row] <;> grind

theorem cancelled (f : Frame n) :
    (expected (CodeEscrowSelect.cancel f)).bind (resolve f) = cancel f := by
  cases row : f.row with
  | none => simp [CodeEscrowSelect.cancel,cancel,row,expected]
  | some r =>
    cases status : r.result <;>
      simp [CodeEscrowSelect.cancel,leg,cancel,release,row,status]
    all_goals repeat' first | rfl | split | contradiction
    all_goals simp [expected,CodeEscrowDecode.exit,resolve,packet,CodeEscrowGuards.account,
      asset,quantity,row] <;> grind

theorem refunded (f : Frame n) :
    (expected (CodeEscrowSelect.refund f)).bind (resolve f) = refund f := by
  cases row : f.row with
  | none => simp [CodeEscrowSelect.refund,refund,row,expected]
  | some r =>
    cases status : r.result <;>
      simp [CodeEscrowSelect.refund,leg,refund,release,row,status]
    all_goals repeat' first | rfl | split | contradiction | omega
    all_goals simp [expected,CodeEscrowDecode.exit,resolve,packet,CodeEscrowGuards.account,
      asset,quantity,row] <;> grind

theorem proposed {x : Loaded} (ok : CodeEscrowImage.Checked x) (f : Frame n) :
    preview x.file f = plan f := by
  rw [CodeEscrowDecode.actual ok]
  cases h : f.method <;> simp only [plan,select,h]
  case create => exact opened f
  case accept => exact accepted f _ _
  case refund => exact refunded f
  case cancel => exact cancelled f
  case main => rfl
  case config => rfl
  case state => rfl
  cases hi : f.eventId <;> cases hc : f.eventCode <;>
    simp only [Option.isNone_none,Option.isSome_none,Option.isSome_some,Option.isNone_some,
      Bool.false_eq_true,ite_false,ite_true,Option.bind_none,Option.bind_some] <;>
    first | rfl | exact accepted f _ _

end SoraSwap.CodeEscrowPlan
