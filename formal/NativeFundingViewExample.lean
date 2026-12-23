/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFundingPrivacy
import NativeFundingExample
import NativeCurlExample

/-!
The accepted transfer requires a whole unit on one plan. The idle
wallet can start at zero. Invalid observations and absent plans give
no answer. No search through the quantity space is evaluated.
-/
namespace SoraSwap.NativeFundingViewExample
open NativeCredentialExample (fixture)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root unit)
open NativeScaleExamples (m)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativeInlineExample (log linked matching)
open NativePrivateHistory (output)
open NativeCurlPayment (release)
open NativeCurlExample (input bytes included)
open NativeFundingPrivacy (view cell Admitted Checked)
open NativeFundingView (answer)
open InlineCurlExample (capture echo failed)
open AssetAccess (Entry)
open AssetPath (Rule)

theorem idle_amount {os} (movement : events os = [transfer]) :
    NativeFundingPeak.summary m os (cell idle) = FundingPlan.empty := by
  simp [NativeFundingPeak.summary,movement,FundingPlan.total,FundingPlan.join,FundingPlan.empty,
    NativeFundingPeak.flow,transfer,NativeWallet.paid,NativeWallet.received,
    NativeFunding.payer,NativeFunding.vault,cell,idle]

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    let read := fun i c => view d [main,idle] i
      (release table fs fixture d [main,idle] start opening bs log (input c))
    Admitted entries table fs fixture d [main,idle] start opening bs z log (input capture) ∧
    read 0 capture = some ⟨unit,0⟩ ∧
    answer (read 0 capture) (unit - 1) = none ∧ answer (read 0 capture) unit = some 0 ∧
    read 1 capture = some FundingPlan.empty ∧ answer (read 1 capture) 0 = some 0 ∧
    read 2 capture = none ∧ read 0 echo = none ∧ read 0 failed = none

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  have yes : output table fs fixture d [main,idle] start opening bs log = some [out] := by
    rw [output,matching,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have pass : release table fs fixture d [main,idle] start opening bs log (input capture) =
      some ([out],bytes) :=
    NativeCurlPayment.success.mpr ⟨included,rfl,InlineCurlExample.success,yes⟩
  have admitted := full fixture d [main,idle] start opening bs z log (input capture)
    (linked e k v h z) trivial trivial (fun _ => rfl) NativeFunding.matches_initial
    NativeFunding.safe exec
  let read := fun i c => view d [main,idle] i
    (release table fs fixture d [main,idle] start opening bs log (input c))
  have first : read 0 capture = some ⟨unit,0⟩ :=
    NativeFundingPrivacy.present.mpr ⟨main,[out],bytes,rfl,pass,(NativeFundingExample.values movement).1⟩
  have second : read 1 capture = some FundingPlan.empty :=
    NativeFundingPrivacy.present.mpr ⟨idle,[out],bytes,rfl,pass,idle_amount movement⟩
  refine ⟨admitted,first,?_,?_,second,?_,NativeFundingPrivacy.withheld.mpr (.inl rfl),
    NativeFundingPrivacy.withheld.mpr (.inr (NativeCurlPayment.withheld InlineCurlExample.echo_refused)),
    NativeFundingPrivacy.withheld.mpr (.inr (NativeCurlPayment.withheld InlineCurlExample.failed_read))⟩
  · change answer (read 0 capture) (unit - 1) = none
    rw [first]; decide +kernel
  · change answer (read 0 capture) unit = some 0
    rw [first]; decide +kernel
  · change answer (read 1 capture) 0 = some 0
    rw [second]; rfl

end SoraSwap.NativeFundingViewExample
