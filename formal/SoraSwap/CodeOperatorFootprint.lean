/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorCommit

/-! Method-specific access to storage, asset definitions and public host
arguments. No abort sends a packet. A failed self-withdrawal
does stage a write. The host must discard it. -/
namespace SoraSwap.CodeOperatorFootprint
open CodeOperatorBlocks (Action)
open CodeOperatorMachine (Cell Event Path Result interpret)
open CodeOperatorSpec (key value spec paths exhaustive)
open CodeOperatorDecode (expected changes writes packets)
open CodePolicy (Loaded)

def reads (a : Action) : List Cell :=
  (match a with
  | .register => [12]
  | .accrue => [12,4,6,9]
  | .bond => [12,13,14,15,16,20]
  | .claim => [12,17,9,4,6]
  | .heartbeat => [12,15,16,25]
  | .request => [12,15,13,29,34,16]
  | .withdraw => [12,29,31,14,13]
  | .state => [12,16,15,20,25,9,17]
  | .unbond => [29,31,34]
  | .main | .delay => []).map key

def edits (p : Path) : List (Cell × Cell) :=
  if p = .withdraw .self then changes .withdraw
  else ((expected p).map (fun raw => changes raw.edit)).getD []

def published : Action → List Cell
  | .register | .delay => [.lit 2]
  | .heartbeat => [value 12,.authority,.lit 2]
  | .request => [value 12,.authority,value 13,.lit 2]
  | .accrue => [.authority,value 6,value 4,.qty,.raw 0,.lit 2]
  | .bond => [value 12,.authority,value 14,value 13,.qty,.raw 0,.lit 2]
  | .withdraw => [value 12,.authority,value 14,value 13,value 29,.raw 0,.lit 2]
  | .claim => [value 12,.authority,value 6,value 4,value 9,.raw 0,.lit 2]
  | _ => []

def registry : Action → List Cell
  | .request => [value 13]
  | _ => []

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k v => (edits p).contains (k,v)
  | .publish v => (published p.action).contains v
  | .definition a | .explicit a => (registry p.action).contains a
  | .payment pc op args => pc == 1363 && op == 44 && args.all (published p.action).contains
  | .test .. => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) && writes (spec p).log == edits p &&
    match (spec p).final with
    | .returned _ => (packets (spec p).log).length ≤ 1
    | .aborted _ _ => decide (writes (spec p).log =
        (if p = .withdraw .self then changes .withdraw else []) ∧ packets (spec p).log = [])

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeOperatorImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p e = true) ∧ writes r.log = edits p ∧
    (∀ i j, r.final = .aborted i j → writes r.log =
      (if p = .withdraw .self then changes .withdraw else []) ∧ packets r.log = []) ∧
    (packets r.log).length ≤ 1 := by
  have cert := List.all_eq_true.mp inspected p (exhaustive p)
  unfold check at cert
  rw [CodeOperatorTrace.image ok] at seen
  cases seen
  obtain ⟨h,other⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨log,saved⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨List.all_eq_true.mp log,eq_of_beq saved,?_⟩
  cases e : (spec p).final <;> simp [e] at other ⊢
  all_goals grind

end SoraSwap.CodeOperatorFootprint
