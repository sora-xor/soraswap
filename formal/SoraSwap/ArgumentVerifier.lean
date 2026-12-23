/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentDelivery

/-! The argument comparison at three points. A preparation can be
refused before signing, a successful browser delivery can be checked
against the verifier's inputs, and admission must echo the same fields. -/
namespace SoraSwap.ArgumentVerifier

open BrowserSubmission (Preparation Delivery Response)
open SigningFiles (Bytes)
open AssetPayload (Fields)
open ArgumentObject (bytes read)
open ArgumentHash (text)
open ArgumentDelivery (Approved)
open MutationConsent (Flags Deployment Endpoint reachesKey)
open Privacy.Source (intentChecks)
open DetachedSigning.Projection (digest)
open SignedCalls (Context)

/-- The native verifier's remaining observations. Neither the computed
    argument digest nor the value supplied by the console is a free input. -/
structure Local where
  size : Nat
  selected : String
  network : String
  artifact : String
  localPayload : Bytes
  keyBound : Bool
  feeValid : Bool

def compare (hash : Bytes → Bytes) (p : Preparation) (x : Local) : Bool :=
  (read p.payload).any fun ps =>
    decide ((bytes ps).length < 2^64) &&
    intentChecks x.size p.raw.outbound x.selected x.network p.raw.scope.network
      p.stable.code.codeHash x.artifact (text (bytes ps)) p.stable.payloadDigest
      x.localPayload p.raw.payload (hash x.localPayload) p.raw.signingMessage x.keyBound x.feeValid

variable {p : Preparation} {x : Local} {hash : Bytes → Bytes} {ps : Fields}
  {norm : String → String} {flags : Flags} {dep : Deployment} {signer : Option Endpoint}
  {url : Endpoint} {c : Context} {d : Delivery c}

def Source (hash : Bytes → Bytes) (p : Preparation) (x : Local) :=
  p.raw.localIntentVerified = true → compare hash p x = true

theorem before (faithful : Source hash p x)
    (reached : reachesKey norm flags dep signer hash p.draft = some url) :
    ∃ ps, read p.payload = some ps ∧
      (∃ result, ArgumentHash.Conforms (bytes ps) result ∧ ArgumentHash.hex result = p.stable.payloadDigest) ∧
      p.stable.code.codeHash = x.artifact ∧ x.size ≤ 2097152 ∧ x.keyBound ∧ x.feeValid ∧
      x.selected = p.raw.scope.account ∧ x.network = p.raw.scope.network ∧
      hash x.localPayload = p.raw.signingMessage ∧ p.raw.signingMessage = hash p.raw.payload ∧
      x.localPayload = p.raw.payload ∧ p.raw.beforeSign < p.stable.created + p.stable.ttl := by
  have reachedSign := (MutationConsent.key_iff.mp reached).2
  obtain ⟨_,_,time,used,_,same⟩ := CallBudget.signing reachedSign
  have ok := faithful used
  rw [compare,Option.any_eq_true] at ok
  obtain ⟨ps,readOK,checks⟩ := ok
  obtain ⟨len,verifier⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨size,selected,network,key,fee,artifact,arguments,message,_,checked,_⟩ :=
    Privacy.intent_before_signature hash p.draft x.size x.selected x.network
      p.stable.code.codeHash x.artifact (text (bytes ps)) p.stable.payloadDigest
      (hash x.localPayload) x.keyBound x.feeValid (fun _ => verifier) reachedSign
  exact ⟨_,readOK,ArgumentHash.text_conforms.mp ⟨of_decide_eq_true len,arguments⟩,artifact,
    size,key,fee,selected.symm,network.symm,message,same,checked,time⟩

theorem denied (faithful : Source hash p x) (bad : compare hash p x = false) :
    reachesKey norm flags dep signer hash p.draft = none := by
  cases hit : reachesKey norm flags dep signer hash p.draft with
  | none => rfl
  | some url =>
    have yes := faithful (MutationConsent.signing hit).2.2.2.2.1
    rw [bad] at yes
    contradiction

theorem mismatch (faithful : Source hash p x) (parsed : read p.payload = some ps)
    (wrong : text (bytes ps) ≠ p.stable.payloadDigest) :
    reachesKey norm flags dep signer hash p.draft = none := by
  apply denied faithful
  simp [compare,parsed,intentChecks,beq_iff_eq,wrong]

/-- Even a constant hash cannot admit a substituted transaction. -/
theorem payload_mismatch (faithful : Source hash p x) (wrong : x.localPayload ≠ p.raw.payload) :
    reachesKey norm flags dep signer hash p.draft = none := by
  apply denied faithful
  cases parsed : read p.payload <;> simp [compare,parsed,intentChecks,beq_iff_eq,wrong]

def observed (d : Delivery c) : Local :=
  ⟨d.exchange.size,d.exchange.selected,d.exchange.nativeNetwork,d.exchange.artifact,
    d.exchange.localPayload,d.exchange.keyBound,d.exchange.feeValid⟩

theorem replay (ok : Approved d ps) :
    compare (digest c.blake) d.prep (observed d) = true := by
  have bound := ok.inputs.check
  have computed := ArgumentHash.text_conforms.mpr bound.computed
  have verified := d.exchange.native (Privacy.reaches_signing _ _ |>.mp d.exchange.reached).2.2.2.2.2.1
  rw [compare,show read d.prep.payload = some ps from bound.inputs.1]
  rw [d.draft,ok.code,show d.exchange.canonical = text (bytes ps) from computed.2.symm,
    show d.exchange.arguments = d.prep.stable.payloadDigest from ok.inputs.receipt.symm.trans ok.stable] at verified
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true computed.1,verified⟩

theorem admitted {response : Response} {expected : String} (ok : Approved d ps)
    (yes : BrowserSubmission.checks d expected response = true) :
    response.stable.payloadDigest = text (bytes ps) ∧
      response.stable.code.codeHash = d.exchange.artifact ∧
      response.tx = expected ∧ response.entry = expected ∧
      response.receiptTx = expected ∧ response.receiptEntry = expected := by
  obtain ⟨_,stable,_,_,_,hashes⟩ := (BrowserSubmission.admitted ..).mp yes
  exact ⟨by rw [stable,ok.stable],by rw [stable,ok.artifact],hashes⟩

end SoraSwap.ArgumentVerifier
