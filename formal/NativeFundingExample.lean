/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFundingReport
import NativeInlineExample

/-!
A real positive opening requirement in the synthetic signed cover payment.
The unique debit is the authorized physical movement in the receipt.
-/
namespace SoraSwap.NativeFundingExample
open NativeCredentialExample (fixture)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root unit)
open NativePolicyExample (opening)
open NativeScaleExamples (m)
open NativeFunding (transfer)
open NativeInlineExample (log linked matching)
open NativePrivateHistory (output)
open NativeFundingPeak (summary Witness)
open NativeFundingReport (Signed Private)
open NativePrivatePayment (Via)
open NativePortfolio (select)
open AssetAccess (Entry)
open AssetPath (Rule)

def Values (os : List NativeCompact.Record) : Prop :=
  summary m os (.balance 7 0) = ⟨unit,0⟩ ∧
  summary m os (.balance 7 1) = ⟨0,unit⟩ ∧
  summary m os (.supply 7) = FundingPlan.empty

theorem values {os} (movement : events os = [transfer]) : Values os := by
  simp [Values,summary,movement,FundingPlan.total,FundingPlan.join,FundingPlan.empty,
    NativeFundingPeak.flow,transfer,NativeWallet.paid,NativeWallet.received,
    NativeFunding.payer,NativeFunding.vault]

theorem singleton {α : Type} {a b : α} {l r : List α} (eq : [a] = l ++ b :: r) :
    l = [] ∧ b = a ∧ r = [] := by
  cases l with
  | nil => cases eq; exact ⟨rfl,rfl,rfl⟩
  | cons _ _ => have := congrArg List.length eq; simp at this

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    events [out] = [transfer] ∧ Values [out] ∧
    Signed entries table fs fixture d [main,idle] start opening bs z [out] log ∧
    Witness entries table fs (select d main) start opening bs z [out] (.balance 7 0) [] transfer [] ∧
    NativeCredentials.Authorized fixture d start bs [] transfer []
      (Via fixture d [main,idle] start bs log [] transfer)

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Private entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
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
  have result := full fixture d [main,idle] start opening bs z [out] log
    (linked e k v h z) (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec yes
  have facts := values movement
  have pos : 0 < (summary d.layout [out] (.balance 7 0)).need := by
    change 0 < (summary m [out] (.balance 7 0)).need
    rw [facts.1]
    decide +kernel
  obtain ⟨pre,event,post,pk,auth⟩ := result.authorization main (by simp) _ pos
  have eq := pk.1.miss.cut
  rw [movement] at eq
  obtain ⟨rfl,rfl,rfl⟩ := singleton eq
  exact ⟨movement,facts,result,pk,auth⟩

end SoraSwap.NativeFundingExample
