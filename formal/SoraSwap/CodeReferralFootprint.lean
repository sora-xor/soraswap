/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralCommit

/-! Method-specific access to storage, asset definitions and public host
arguments. Aborts produce no packets or storage changes. -/
namespace SoraSwap.CodeReferralFootprint
open CodeReferralBlocks (Action)
open CodeReferralMachine (Cell Event Path Result interpret)
open CodeReferralSpec (key fixed value installed spec paths exhaustive)
open CodeReferralDecode (expected changes writes packets)
open CodePolicy (Loaded)

def counts (who : Cell) := [17,19,22,23].map fun i => key i who

def reads : Action → List Cell
  | .bind => [key 20]
  | .parent => [key 20,key 20 .parent]
  | .claim => [key 20,key 17,.lit 21,.lit 6,.lit 3,key 22,key 23]
  | .accrue => [key 20,.lit 3,.lit 6,key 10,.lit 11,key 17,key 19,
      key 17 (value 10),key 19 (value 10)]
  | .config => [.lit 3,.lit 6,.lit 21,.lit 11,.lit 27]
  | .mirror => [key 20,key 10,.lit 21,.lit 11,.lit 27] ++ counts .member ++ counts (value 10)
  | .main | .init => []

def edits (p : Path) : List (Cell × Cell) :=
  if p = .init .valid then writes installed
  else ((expected p).map (fun raw => changes raw.edit)).getD []

def published : Action → List Cell
  | .init | .bind => [.lit 2]
  | .parent => [.member,.parent,.lit 2]
  | .claim => [.authority,value 20,fixed 6,fixed 3,value 17,.raw 0,.lit 2]
  | .accrue => [fixed 3,.authority,fixed 6,.qty,.raw 0,fixed 11,.lit 2]
  | _ => []

def registry : Action → List Cell
  | .accrue => [fixed 3]
  | _ => []

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k v => (edits p).contains (k,v)
  | .publish v => (published p.action).contains v
  | .definition a | .explicit a => (registry p.action).contains a
  | .payment pc op args => pc == 1703 && op == 44 && args.all (published p.action).contains
  | .test .. => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) && writes (spec p).log == edits p &&
    match (spec p).final with
    | .returned _ => (packets (spec p).log).length ≤ 1
    | .aborted _ _ => decide (writes (spec p).log = [] ∧ packets (spec p).log = [])

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem inspected : paths.all check = true := by decide +kernel

variable {x : Loaded} {p : Path} {r : Result}

theorem bounded (ok : CodeReferralImage.Checked x) (seen : interpret x.file p = some r) :
    (∀ e ∈ r.log, allowed p e = true) ∧ writes r.log = edits p ∧
    (∀ i j, r.final = .aborted i j → writes r.log = [] ∧ packets r.log = []) ∧
    (packets r.log).length ≤ 1 := by
  have cert := List.all_eq_true.mp inspected p (exhaustive p)
  unfold check at cert
  rw [CodeReferralTrace.image ok] at seen
  cases seen
  obtain ⟨h,other⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨log,saved⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨List.all_eq_true.mp log,eq_of_beq saved,?_⟩
  cases e : (spec p).final <;> simp [e] at other ⊢
  all_goals grind

end SoraSwap.CodeReferralFootprint
