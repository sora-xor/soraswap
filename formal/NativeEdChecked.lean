/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdVerify
import NativeHttpBody
import NativeEdExample
import SoraSwap.EdSentExample

/-! A positive, nonempty signed payment for both supported line endings. -/
namespace SoraSwap.NativeEdChecked
open SignedExample (sig)
open NativeHttpBody (digest)
open NativeEdExample (linked pair reject)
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
open NativePrivateHistory (Linked)
open NativeEdVerify (Report Checked Read passed output)
open PrivateSelection (config)
open AssetAccess (Entry)
open AssetPath (Rule)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem valid : EdDelivery.Correct (EdDelivery.project delivery.sent) := by
  refine ⟨⟨sig,?_,EdSentExample.payment⟩,?_⟩
  · exact congrFun delivery.sent.decoded "signature_b64"
  · dsimp only [EdDelivery.project,SignedCalls.Sent.req]
    rw [EdSentExample.network delivery.sent rfl]
    change EdDelivery.Evidence pk NativeOwnerDelivery.httpMessage
      (SignatureEncoding.encode NativeOwnerDelivery.outer)
    apply EdSentExample.evidence
    rw [NativeOwnerDelivery.httpMessage,CanonicalRequest.signed]
    dsimp only [RequestSigning.Projection.request,DetachedSigning.Projection.target]
    rw [digest]
    decide +kernel

theorem signatures (lf : Bool) : passed (log sk lf) = true := by
  change (EdDelivery.check (EdDelivery.project delivery.sent) && true) = true
  rw [EdDelivery.correct.mpr valid]
  rfl

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out, ∀ k v h, ∃ z, ∀ v' h' pad,
    let d := settings v' h' pad
    let bs := [fund e k v h z]
    events [out] = [transfer] ∧ NativeFundingExample.Values [out] ∧
    ∀ lf, Linked derive bs (log sk lf) ∧
      output table fs d [main,idle] start opening bs (log sk lf) = some [out] ∧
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
  have ok : output table fs d [main,idle] start opening bs (log sk lf) = some [out] := by
    refine NativeEdVerify.output_iff.mpr ⟨signatures lf,?_⟩
    have yes := (NativeCredentialExample.exact_key e k v h z).mpr pair
    apply (NativePrivateHistory.output_iff read).mpr
    refine ⟨stable,?_⟩
    rw [NativeCredentialPrivacy.output,yes,NativeCredentials.run,ite_eq_left rfl]
    exact accepted
  have result := full d [main,idle] start opening bs z [out] (log sk lf) read
    (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe exec ok
  exact ⟨read,ok,result,result.every [] transfer [] movement (by decide +kernel),reject lf⟩

end SoraSwap.NativeEdChecked
