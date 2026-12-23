/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WireCheck

/-! The public projection of an approved submission passes the wire
checks. Compare candidate receipts with the exact request, keeping
the signature evidence separate from the metadata comparison. -/
namespace SoraSwap.WireMatch
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open CanonicalRequest (Request Accepted signed)
open RequestSigning.Projection (Network Headers)
open Authority.Projection (authority)
open AccountHeader (identifier)
open I105Readings.Projection (decode resolve)
open SignerTimeline (Population)
open BrowserSubmission (Delivery)
open SignatureEncoding (encode)
open DetachedSigning.Projection (digest)
open WireCheck (View view check)

variable {chain : UInt16} {net : Network} {p : Population} {j : Nat} {req : Accepted}
    {d : Delivery (p.context j)} {sig : String}

theorem evidence {tool : SigningResult.Projection.RunTool} {sk pk : Seed} {msg : Bytes}
    (checked : EdDelivery.Checked tool sk pk msg sig) : EdDelivery.Evidence pk msg sig := by
  obtain ⟨raw,_,_,_,_,candidate,_,verified,_⟩ := checked
  exact ⟨raw,(SignatureEncoding.candidate_iff.mp candidate).2,verified⟩

theorem signatures (wire : WireOrigin.Sent chain net p j req d sig) :
    EdDelivery.Correct (WireCheck.input p.blake (p.sha j) (p.verification j) req.val (view d)) := by
  have first := evidence wire.signatures.inner
  have last := evidence wire.signatures.outer
  rw [← wire.signatures.confirmed.profile] at first last
  refine ⟨⟨sig,wire.signature,first⟩,?_⟩
  rw [WireCheck.input,wire.request]
  exact last

theorem publicCheck (wire : WireOrigin.Sent chain net p j req d sig)
    (codec : p.fields j = BodyCodec.decode)
    (aliasFree : BodyCodec.decode req.val.body "contract_alias" = none) :
    check chain net p.blake (p.sha j) (p.verification j) req.val (view d) = true := by
  have fields : (p.context j).fields d.sent.req.body = BodyCodec.decode req.val.body := by
    rw [wire.request]
    exact congrFun codec _
  have h := wire.delivered
  obtain ⟨header,controller⟩ := WireSpelling.canonical d.sent
  have address := h.address
  have entry := h.entry
  have route := h.evidence.route
  have tx := h.evidence.payload
  rw [fields] at controller address entry tx
  rw [← h.evidence.matchPayload] at tx
  rw [← wire.request] at route
  refine WireCheck.accepted.mpr ⟨?_,?_,?_,signatures wire⟩
  · exact decide_eq_true ⟨wire.network,wire.selected⟩
  · exact decide_eq_true ⟨wire.principal,wire.account.1.trans (congrArg some wire.principal.symm),
      controller,header,wire.header⟩
  · exact decide_eq_true ⟨route.1,route.2.1,route.2.2,address,aliasFree,entry,tx,wire.timestamp,wire.nonce⟩

def Same (a b : View) :=
  a.network = b.network ∧ a.account = b.account ∧ a.address = b.address ∧ a.entry = b.entry ∧
  a.payload = b.payload ∧ a.headers.publicKey = b.headers.publicKey ∧
  a.headers.account = b.headers.account ∧ a.headers.timestamp = b.headers.timestamp ∧
  a.headers.nonce = b.headers.nonce

variable {blake sha : Bytes → Bytes} {pk : Seed} {q : Request} {v u : View}

theorem exact (ok : check chain net blake sha pk q v = true) :
    check chain net blake sha pk q u = true ↔ Same v u ∧
      EdDelivery.Evidence pk (signed sha q) u.headers.signature := by
  constructor
  · intro pass
    exact ⟨(WireCheck.unique ok pass).2.2.2,(WireCheck.accepted.mp pass).2.2.2.2⟩
  · rintro ⟨⟨netEq,account,addr,entry,payload,key,head,time,nonce⟩,outer⟩
    obtain ⟨network,identity,route,inner,_⟩ := WireCheck.accepted.mp ok
    apply WireCheck.accepted.mpr
    unfold WireCheck.network at network
    unfold WireCheck.identity at identity
    unfold WireCheck.route at route
    simp only [WireCheck.input] at inner
    rw [netEq] at network
    rw [account,key,head] at identity
    rw [addr,entry,payload,time,nonce] at route
    rw [payload] at inner
    exact ⟨network,identity,route,inner,outer⟩

theorem refused {other : UInt16} {next : Network} {key : Seed}
    (ok : check chain net blake sha pk q v = true)
    (bad : chain ≠ other ∨ net ≠ next ∨ pk ≠ key ∨ ¬Same v u) :
    check other next blake sha key q u = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨a,b,c,matchAll⟩ := WireCheck.unique ok pass
  exact bad.elim (· a) fun x => x.elim (· b) fun y => y.elim (· c) (· matchAll)

end SoraSwap.WireMatch
