/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentCommit

/-! Method-specific access to storage, asset definitions and public host
arguments. A failed fee leg can follow two proposed payments. -/
namespace SoraSwap.CodeIntentFootprint
open CodeIntentBlocks (Action)
open CodeIntentMachine (Cell Event Path Result interpret)
open CodeIntentSpec (key required fee net spec paths exhaustive)
open CodeIntentDecode (edit writes packets)
open CodePolicy (Loaded)

def reads : Action → List Cell
  | .create => [key 10,.lit 15]
  | .config => [.lit 15,.lit 35]
  | .main | .init => []
  | .state => [10,37,9,5,6,7,8,42,38,39].map key
  | .cancel => .lit 15 :: required.map key
  | .fill => .lit 15 :: .lit 35 :: required.map key

def edits : Path → List (Cell × Cell)
  | .init false => [(.lit 15,.encoded 16 .vault),(.lit 35,.encoded 16 .treasury)]
  | .create (.deposit _ false) => edit .opened
  | .cancel (.transfer .zero) | .cancel (.transfer .paid) => edit .cancelled
  | .fill (.settle d _ _ _ .zero) | .fill (.settle d _ _ _ .paid) => edit (.filled d)
  | _ => []

def published : Action → List Cell
  | .init => [.vault,.treasury,.lit 3]
  | .create => [.lit 3,.input,.output,.authority,.field 15,.qty,.raw 0]
  | .cancel => [.lit 3,.authority,.field 10,.field 15,.field 2,.field 5,.raw 0]
  | .fill =>
    [.lit 3,.authority,.field 15,.field 35,.field 10,.field 2,.field 4,.field 7,
     .amountOut,net false,net true,fee false,fee true,.raw 0]
  | _ => []

def registry : Action → List Cell
  | .create => [.input]
  | .fill => [.field 2,.field 4]
  | _ => []

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k v => (edits p).contains (k,v)
  | .publish v => (published p.action).contains v
  | .definition a | .explicit a => (registry p.action).contains a
  | .payment pc op args => pc == 1768 && op == 44 && args.all (published p.action).contains
  | .test .. => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) && writes (spec p).log == edits p &&
    match (spec p).final with
    | .returned _ => (packets (spec p).log).length ≤ 3
    | .aborted _ _ => decide (writes (spec p).log = [] ∧ (packets (spec p).log).length ≤ 2)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeIntentImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p e = true) ∧ writes r.log = edits p ∧
    (∀ i j, r.final = .aborted i j → writes r.log = [] ∧ (packets r.log).length ≤ 2) ∧
    (packets r.log).length ≤ 3 := by
  have cert := List.all_eq_true.mp inspected p (exhaustive p)
  unfold check at cert
  rw [CodeIntentTrace.image ok] at seen
  cases seen
  obtain ⟨h,other⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨log,saved⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨List.all_eq_true.mp log,eq_of_beq saved,?_⟩
  cases e : (spec p).final <;> simp [e] at other ⊢
  all_goals grind

end SoraSwap.CodeIntentFootprint
