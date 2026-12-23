/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TickSettlement

/-!
Synthetic settlement examples. The two opposite trades return all balances
to their initial amounts. Only the forward order is funded. The final
relay also tests admission at the intermediate state containing its input.
-/
namespace SoraSwap.TickSettlementExamples
open TickSettlement
open TwammReplay (Entry)
open Ledger (State Admit run commit)
open FundingLedger (required check)

def venue : Layout 3 := ⟨fun d => if d then 10 else 11,0,1,2⟩

def start : State 3 where
  policy a := if a = 10 ∨ a = 11 then .closed else .absent
  supply a := if a = 10 then 7 else if a = 11 then 4 else 0
  balance a i := if a = 10 ∧ i = 0 then 7 else if a = 11 ∧ i = 2 then 4 else 0

def first : Entry := (.route true 7 4,some (.amount 4))
def second : Entry := (.route false 4 7,some (.amount 7))
def cycle : List Entry :=
  [(.quote true 7 0,some (.amount 4)),first,(.quote false 4 0,some (.amount 7)),second]
def ops := cycle.flatMap (movements venue)
def allow : Admit 3 := fun _ _ => true

theorem roundtrip :
    ops.length = 8 ∧ required ops (.balance 10 1) = 0 ∧ required ops (.balance 11 1) = 0 ∧
    ∃ t, run allow start ops = some t ∧ Receipt allow start t ops venue cycle ∧
      t.balance 10 0 = 7 ∧ t.balance 11 2 = 4 := by
  have live : (run allow start ops).isSome = true := by decide +kernel
  obtain ⟨t,paid⟩ := Option.isSome_iff_exists.mp live
  have accepted : Receipt allow start t ops venue cycle := receipt rfl paid
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,t,paid,accepted,?_⟩
  rw [accepted.balances]
  decide +kernel

theorem reversed :
    required ([second,first].flatMap (movements venue)) (.balance 11 0) = 4 ∧
    ¬ Covered start venue [second,first] ∧ Rejected allow start venue [second,first] := by
  refine ⟨by decide +kernel,?_,?_⟩
  · rw [← funding,← FundingLedger.check_iff]
    decide +kernel
  · apply rejection.mp
    apply Option.isNone_iff_eq_none.mp
    decide +kernel

def denyLast : Admit 3 := fun s o =>
  match o.action with
  | .transfer i j _ => !(i == 1 && j == 0 && o.asset == 10 && s.balance 10 1 == 7)
  | _ => true

theorem lastRelay :
    check start ops = true ∧ Rejected denyLast start venue cycle ∧
    commit denyLast start ops = start ∧
    ∃ v, Refusal denyLast start ops 7 ⟨10,.transfer 1 0 7⟩ v ∧
      v.balance 10 1 = 7 ∧ v.balance 10 0 = 0 := by
  have failed : run denyLast start ops = none :=
    Option.isNone_iff_eq_none.mp (by decide +kernel)
  refine ⟨by decide +kernel,rejection.mp failed,by rw [commit,failed]; rfl,?_⟩
  let v := (run denyLast start (ops.take 7)).getD start
  have prior : run denyLast start (ops.take 7) = some v := by
    have good : (run denyLast start (ops.take 7)).isSome = true := by decide +kernel
    obtain ⟨t,eq⟩ := Option.isSome_iff_exists.mp good
    simp [v,eq]
  refine ⟨v,⟨by decide +kernel,prior,Or.inl ?_⟩,?_,?_⟩
  all_goals unfold v; decide +kernel

/-- Exercise equal assets and endpoint aliases independently of the market
    and venue separation checks on real posted ticks. -/
theorem aliases :
    check start (movements ⟨fun _ => 10,0,2,2⟩ (.route true 7 7,some (.amount 7))) = true ∧
    check start (movements ⟨fun _ => 10,0,0,0⟩ (.route true 7 8,some (.amount 8))) = false := by
  decide +kernel

end SoraSwap.TickSettlementExamples
