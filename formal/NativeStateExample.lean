/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStateEvidence
import NativeRecalculationExample

/-! Nonvacuity on the synthetic signed reserve example. It has one
    transfer and no indexed amount reads. No live execution is asserted. -/
namespace SoraSwap.NativeStateExample
open NativeStateEvidence (Interval install release)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePolicyExample (opening)
open NativePrivateExample (log inspection)
open NativeIntent.Reserve (ticket resolver approval)
open NativeDirectory.Reserve (batch selected)
open PermitFunding (people)
open SignedFunding (start root)
open SignedExample (sk)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetBindings (all)

def frame : StateReading.Frame := ⟨ticket,[.payment],[]⟩
def input (b : NativeSeries.Block people 2) : Interval people 2 := ⟨b,fun _ _ _ => none,[frame]⟩
def fixture (w : StateRoot.Word) : StateHistory.Anchor := ⟨w,[StateHistory.evidence frame]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem empty (c : StateCell.Codec) (t : AssetIntent.Ticket) (addr : String) (q : StateReading.Query) :
    StateReading.read c [frame] t addr q = none := by
  simp only [StateReading.read,List.find?_cons]
  split <;> rfl

theorem original (c : StateCell.Codec) (b : NativeSeries.Block people 2)
    (eq : b.scope.resolve = resolver) : install c (input b) = b := by
  have unchanged : StateReading.resolve c (fun _ _ _ => none) [frame] resolver = resolver := by
    have observed : (fun (t : AssetIntent.Ticket) a label i =>
        if StateReading.external label then (if t.address = a then none else none)
        else (StateReading.read c [frame] t a ⟨i,label,none⟩).join) = resolver.storage.observed := by
      funext t addr label i
      simp only [empty,ite_self,Option.join_none]
      rfl
    unfold StateReading.resolve
    rw [observed]
    simp only [empty]
    rfl
  unfold install NativeRecalculation.replace input
  dsimp only
  rw [eq,unchanged,← eq]
  rfl

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad lf profile w,
    release table all (settings v' h' pad) [main,idle] start opening [input (fund e k v h z)]
      (log sk lf) (inspection true) profile (fixture w) [] = some [out]

theorem verified {entries : List Entry} {table : List Rule}
    (prior : NativeRecalculationExample.Example entries table) : Example entries table := by
  obtain ⟨e,mem,name,out,each⟩ := prior
  refine ⟨e,mem,name,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad lf profile w
  apply NativeStateEvidence.release_iff.mpr
  refine ⟨?_,?_,?_⟩
  · exact Bool.and_eq_true_iff.mpr ⟨StateHistory.same_iff.mpr rfl,rfl⟩
  · rw [NativeStateEvidence.check,original _ _ rfl]
    refine Bool.and_eq_true_iff.mpr ⟨?_,rfl⟩
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (show [ticket].Nodup by simp),?_⟩
    have eq1 : NativeStateEvidence.policy start (fund e k v h z) = NativeDirectory.Reserve.policy e := by
      simp only [NativeStateEvidence.policy,NativeSeriesProof.approvals,NativeDirectory.Reserve.policy,
        fund,NativeDisclosureExample.receipt,NativeDisclosure.capture]
    have eq2 : StateHistory.committed start (input (fund e k v h z)).original.steps = [batch e] := rfl
    rw [eq1,eq2]
    change StateHistory.pairs ⟨profile,369⟩ (NativeDirectory.Reserve.policy e) [frame] [batch e] = true
    rw [StateHistory.pairs,StateHistory.bind,ite_eq_right (by exact Bool.false_ne_true),
      selected name,Option.any_some]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨rfl,decide_eq_true rfl⟩,decide_eq_true rfl⟩,rfl⟩
  · rw [List.map_cons,original _ _ rfl]
    exact (good v' h' pad lf).1

end SoraSwap.NativeStateExample
