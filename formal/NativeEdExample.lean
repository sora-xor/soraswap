/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdPayment
import NativeFundingExample

/-!
The approved reserve payment with an RFC key pair in both signer
observations. Signatures, hashes of payment messages and runtime
responses are still fixtures.
-/
namespace SoraSwap.NativeEdExample
open EdPublic (derive)
open SignedExample (sk pk)
open NativeOwnerDelivery (delivery)
open NativeSeriesExample (fund settings)
open NativePortfolioExample (main idle)
open NativePortfolioProof (events)
open SignedFunding (start root unit)
open NativePolicyExample (opening)
open NativeFunding (transfer)
open NativePrivateExample (source log keys chosen)
open NativePrivateHistory (Linked output)
open NativeEdPayment (Report Checked Read)
open PrivateSelection (config)
open AssetAccess (Entry)
open AssetPath (Rule)

theorem pair : pk = derive sk :=
  EdVectors.published.1.symm

theorem linked (lf : Bool) (e k v h z) :
    Linked derive [fund e k v h z] (log sk lf) := by
  refine ⟨?_,rfl⟩
  intro x hit
  obtain rfl := List.mem_singleton.mp hit
  exact ⟨369,369,NativeCredentialReceipt.read_ok
    (PrivateSelection.borrowed.mpr ⟨sk,chosen keys.1 lf,pair,rfl⟩)⟩

theorem reject (lf : Bool) :
    CredentialReads.borrow derive (config (source EdVectors.test2 lf)) = none := by
  have pos : PrivateRecord.Nonzero EdVectors.test2 := ⟨0x4c,by decide +kernel,by decide⟩
  have wrong : derive EdVectors.test2 ≠ pk := by
    rw [EdVectors.published.2.1]
    decide +kernel
  cases result : CredentialReads.borrow derive (config (source EdVectors.test2 lf)) with
  | none => rfl
  | some k =>
    obtain ⟨seed,choice,key,_⟩ := PrivateSelection.borrowed.mp result
    have same := CredentialReads.unique (PrivateSelection.source_iff.mpr (chosen pos lf))
      (PrivateSelection.source_iff.mpr choice)
    subst seed
    exact (wrong key.symm).elim

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    events [out] = [transfer] ∧ NativeFundingExample.Values [out] ∧
    ∀ lf, Linked derive bs (log sk lf) ∧
      output table fs derive d [main,idle] start opening bs (log sk lf) = some [out] ∧
      Report entries table fs d [main,idle] start opening bs z [out] (log sk lf) ∧
      NativeCredentials.Authorized derive d start bs [] transfer []
        (Read d [main,idle] start bs (log sk lf) [] transfer) ∧
      CredentialReads.borrow derive (config (source EdVectors.test2 lf)) = none

theorem verified {entries table fs} (prior : NativePortfolioExample.Example entries table fs)
    (full : Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,mem,identity,out,each⟩ := prior
  refine ⟨e,mem,identity,out,?_⟩
  intro k v h
  obtain ⟨z,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  let d := settings v' h' pad
  let bs := [fund e k v h z]
  obtain ⟨exec,movement,_,_,_,accepted,_⟩ := test v' h' pad
  refine ⟨movement,NativeFundingExample.values movement,?_⟩
  intro lf
  have read := linked lf e k v h z
  have stable : PrivateHistory.Stable (log sk lf) := by
    intro i delivery a hit
    have same := List.mem_singleton.mp hit
    cases same
    exact chosen keys.1 lf
  have ok : output table fs derive d [main,idle] start opening bs (log sk lf) = some [out] := by
    have yes := (NativeCredentialExample.exact_key e k v h z).mpr pair
    apply (NativePrivateHistory.output_iff read).mpr
    refine ⟨stable,?_⟩
    rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have result := full d [main,idle] start opening bs z [out] (log sk lf) read
    (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec ok
  exact ⟨read,ok,result,result.every [] transfer [] movement (by decide +kernel),reject lf⟩

end SoraSwap.NativeEdExample
