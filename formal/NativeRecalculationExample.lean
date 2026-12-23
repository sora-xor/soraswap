/- SPDX-License-Identifier: Apache-2.0 -/
import NativeRecalculation
import NativeOperationExample
import NativeContinuityExamples

/-! A signed reserve transfer satisfies the stronger release. The mixed
    hub history establishes isolation but fails the product selection. -/
namespace SoraSwap.NativeRecalculationExample
open NativeRecalculation (scope release At)
open NativeProductScope (strict)
open NativeSeriesExample (settings fund)
open NativePortfolioExample (main idle)
open NativePolicyExample (opening)
open PermitFunding (payment)
open SignedFunding (start output root)
open NativePrivateExample (log inspection)
open SignedExample (sk)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetBindings (all)

namespace Basket
open N3xContinuityExamples (hub history policy projected pass)
open NativeContinuityExamples.Basket (window notices)

theorem isolation (p : SignerTimeline.Population) :
    NativeContinuity.check policy (window hub) (notices p) = true ∧
    strict (window hub) (PostedHistory.posted N3xIntentExamples.opening (history p)) = false := by
  refine ⟨(NativeContinuityExamples.Basket.accepted p).1,?_⟩
  rw [projected]
  exact NativeProductScope.outside (b := PostedHistory.batch (pass 0 2))
    (List.mem_cons_of_mem _ List.mem_cons_self) (by decide +kernel)

theorem own :
    strict (window hub)
      [PostedHistory.batch (N3xContinuityExamples.fund N3xIntentExamples.ctx.auth),
       PostedHistory.batch N3xContinuityExamples.redeem,PostedHistory.batch N3xContinuityExamples.pay] =
      true := by
  decide +kernel

end Basket

def Example (entries : List Entry) (table : List Rule) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad lf,
    let bs := [fund e k v h z]
    release table all (settings v' h' pad) [main,idle] start opening bs
      (log sk lf) (inspection true) = some [out] ∧
    At start bs 0 e payment start output

set_option maxRecDepth 8192 in
theorem verified {entries : List Entry} {table : List Rule}
    (prior : NativeOperationExample.Example entries table) : Example entries table := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,good⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad lf
  obtain ⟨report,receipt,_⟩ := (good v' h' pad).1 lf
  have inScope : scope start [fund e k v h z] = true := by
    rw [scope,scope,Bool.and_true,strict,List.all_eq_true]
    intro b _
    rfl
  have scales : NativeRecalculation.priced (settings v' h' pad) [fund e k v h z] = true := by
    simp only [NativeRecalculation.priced,List.all_cons,List.all_nil,Bool.and_true]
    rw [List.all_eq_true]
    intro app _
    rw [Option.all_eq_true]
    intro ops _
    rw [List.all_eq_true]
    intro op _
    exact decide_eq_true rfl
  exact ⟨NativeRecalculation.release_iff.mpr ⟨inScope,scales,report.requests.released⟩,
    NativeRecalculation.atReceipt report inScope receipt⟩

end SoraSwap.NativeRecalculationExample
