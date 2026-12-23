/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinWalk

/-!
Check a proposed payment with repeated quote_bin calls and an
independent final minimum-output and full-spend test. The preconditions
require live bin links, prices, scales and reserves from one snapshot.
-/
namespace SoraSwap.CodeBinReplay
open CodeBinBundle (Checked)
open CodeBinEval (Host)
open CodeBinOffer (Prices Scales)
open CodeBinWalk (Trace model walk)
open CodeImage (File)
open SwapExecution (Pool keys posted)
open SwapArithmetic.Projection (inputTick plan)

def simulate (f : File) (e : Host) (p : Pool) (step : Int) (amount : Nat) : Option Trace := do
  guard (0 < amount ∧ inputTick p.cfg ∣ amount)
  walk f e p step p.limit (BinIndex.candidates p.ids p.active p.step) amount

def accept (amount minimum : Nat) (full : Bool) (t : Trace) : Option (Nat × Nat) :=
  let used := amount - t.plan.remaining
  if 0 < used ∧ (full = true → used = amount) ∧ minimum ≤ t.plan.output then
    some (used,t.plan.output)
  else none

def run (f : File) (e : Host) (p : Pool) (step : Int) (amount minimum : Nat) (full : Bool) :=
  (simulate f e p step amount).bind (accept amount minimum full)

structure Matching (e : Host) (p : Pool) (step : Int) : Prop where
  scales : Scales e p.cfg
  prices : Prices p step
  links : BinIndex.Valid p.ids p.active p.step

variable {e : Host} {p : Pool} {step : Int} {f : File} {amount minimum used paid : Nat}
  {full : Bool}

theorem planned (image : Checked f) (ok : Matching e p step)
    (pos : 0 < amount) (aligned : inputTick p.cfg ∣ amount) :
    simulate f e p step amount = some (model p (keys p amount) amount) := by
  have live : BinIndex.candidates p.ids p.active p.step ⊆ p.ids :=
    fun k mem => ((BinIndex.candidate_keys ok.links).2 k |>.mp mem).1
  simp only [simulate,guard,ite_eq_left (And.intro pos aligned),Option.bind_eq_bind,
    Option.pure_def,Option.bind_some]
  exact CodeBinWalk.agreement image ok.scales ok.prices _ _ _ live pos aligned

theorem permitted (image : Checked f) (ok : Matching e p step)
    (amount minimum : Nat) (full : Bool) :
    run f e p step amount minimum full = SwapExecution.execute p amount minimum full := by
  by_cases good : 0 < amount ∧ inputTick p.cfg ∣ amount
  · rw [run,planned image ok good.1 good.2,Option.bind_some,SwapExecution.execute,
      SwapArithmetic.Projection.run]
    simp only [(RouteBinQuote.aligned p.cfg amount).mpr good.2,true_and]
    rfl
  have declined : SwapExecution.execute p amount minimum full = none := by
    cases h : SwapExecution.execute p amount minimum full with
    | none => rfl
    | some pair =>
      obtain ⟨g,v⟩ := pair
      obtain ⟨tick,_,_,pos,limit,_⟩ := SwapArithmetic.accepted h
      exact False.elim (good ⟨Nat.lt_of_lt_of_le pos limit,tick⟩)
  rw [declined,run,simulate,guard,ite_eq_right good]
  rfl

structure Confirmed (f : File) (e : Host) (p : Pool) (step : Int) (amount minimum used paid : Nat)
    (full : Bool) (t : Trace) : Prop where
  replayed : simulate f e p step amount = some t
  matched : accept amount minimum full t = some (used,paid)
  visits : t.visits = keys p amount
  bound : t.visits.length ≤ p.limit
  writes : t.changes = posted p amount
  unique : (t.changes.map SwapExecution.Write.key).Nodup
  balance : t.plan.remaining + used = amount
  split : t.plan.reserves + t.plan.fees = used
  output : t.plan.output = paid
  report : SwapExecution.Report p amount minimum used paid full

theorem confirmed (image : Checked f) (ok : Matching e p step)
    (result : run f e p step amount minimum full = some (used,paid)) :
    ∃ t, Confirmed f e p step amount minimum used paid full t := by
  have cleared := (permitted image ok amount minimum full).symm.trans result
  have report := SwapExecution.execution ok.links cleared
  obtain ⟨tick,_,_,pos,limit,_,_,_,split,balance⟩ := SwapArithmetic.accepted cleared
  have replayed := planned image ok (Nat.lt_of_lt_of_le pos limit) tick
  rw [run,replayed,Option.bind_some] at result
  refine ⟨_,replayed,result,rfl,report.visitBound,rfl,report.unique,?_,split,?_,report⟩
  · rw [Nat.add_comm]
    exact balance
  · simp only [accept] at result
    split at result
    · exact (Prod.mk.inj (Option.some.inj result)).2
    · contradiction

theorem equivalent (image : Checked f) (ok : Matching e p step) :
    (∃ t, Confirmed f e p step amount minimum used paid full t) ↔
      SwapExecution.execute p amount minimum full = some (used,paid) := by
  rw [← permitted image ok]
  constructor
  · rintro ⟨t,h⟩
    rw [run,h.replayed,Option.bind_some,h.matched]
  · exact confirmed image ok

end SoraSwap.CodeBinReplay
