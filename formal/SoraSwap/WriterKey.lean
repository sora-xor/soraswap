/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterReceipt
import SoraSwap.KeyContinuity
import SoraSwap.SharedSafety

/-!
Link a committed row to the earliest browser release observed across
profiles using the same secret. Interpret the submitted fields under the
charged profile's directory, even if the releasing profile is different.
-/
namespace SoraSwap.WriterKey
open MultiSigner (Step Call Row journal events)
open SignerTimeline (Population)
open CanonicalRequest (Accepted signed Bytes)
open BrowserSubmission (Delivery)
open PostedHistory (Policy)
open WriterReceipt (Receipt)
open KeyContinuity (Loaded SameClock Published written)
open ClientEcho.Projection (signerKey passed)
open SigningKeys.Projection (parse)

variable {p : Population} {n : Nat} {k j : Nat} {req : Accepted} {d : Policy n}
  {delivery : Delivery (p.context j)} {s t u v : Ledger.State n} {xs l r : List (Step p n)}
  {before after : List (Row n)} {row : Row n} {x : Call n} {a : AssetPermit.Approval n}
  {left right : List (Ledger.Op n)}

structure Signed (users : MultiSigner.Directory) (k : Nat) (req : Accepted) (i : WriterBody.Input)
    (j : Nat) (delivery : Delivery (p.context j)) : Prop where
  same : p.secret k = p.secret j
  publicKey : p.verification k = p.verification j
  request : req.val = delivery.sent.req
  preparation : WriterBody.prepared users k delivery.prep = some i
  messages : ∃ sig, BrowserSubmission.Bound delivery sig ∧
    DetachedSigning.Attested delivery.sent.tx (p.secret k) (p.verification k)
      (DetachedSigning.Projection.digest p.blake delivery.exchange.localPayload) sig ∧
    DetachedSigning.Attested delivery.sent.http (p.secret k) (p.verification k)
      (signed (p.sha k) req.val) delivery.wire.headers.signature

theorem signedBy {users : MultiSigner.Directory} {i : WriterBody.Input}
    (read : WriterBody.decode users k req.val.body = some i)
    (source : SharedSafety.Released p k req j delivery) (codec : p.fields j = BodyCodec.decode) :
    Signed (p := p) users k req i j delivery := by
  obtain ⟨same,pk,request,msg,sig,bound,_⟩ := source
  change p.secret k = p.secret j at same
  refine ⟨same,pk.symm,request,?_,sig,bound,?_,?_⟩
  · have fields : BodyCodec.decode req.val.body = (p.context j).fields delivery.sent.req.body := by
      rw [request,← codec]; rfl
    simp only [WriterBody.decode,fields,bound.authority,bound.address,bound.entry,bound.payload] at read
    exact read
  · rw [same,← pk]
    exact bound.evidence.inner
  rw [same,← pk,msg]
  exact bound.evidence.outer

/-- The seed read from a stable configuration for the releasing
    profile is also the charged credential's seed. The output guarantee
    applies only to a passing scan with that configuration. -/
theorem protectedOutput {users : MultiSigner.Directory} {i : WriterBody.Input}
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials} {files : List (Bool × Bytes)}
    (release : Signed (p := p) users k req i j delivery)
    (loaded : Loaded decode prod first second key delivery) (clock : SameClock first second)
    (ok : Published user key out) (source : creds.privateKey = decode first.raw)
    (safe : passed codecs creds files = true) :
    let raw := (files.map Prod.snd).flatten
    parse .secret (signerKey key) = some (p.secret k) ∧
    PrivateRecordPrivacy.TextSafe (p.secret k) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (written out) view ∧ ¬ List.IsInfix (SigningBoundary.der (p.secret k)) view := by
  rw [release.same]
  exact ⟨(KeyContinuity.selected loaded clock).2.2,KeyContinuity.excluded loaded clock ok source safe⟩

theorem secure (directory : SharedSafety.Coherent (events xs))
    (ok : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (receipt : Receipt d s xs before row after l x r left right u v t a req) :
    SharedSafety.Secure xs l r t a.ticket.key req ∧
    ∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
      Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery := by
  obtain ⟨key,q,tag,_,_,checked⟩ := SharedSafety.atCall directory ok receipt.history receipt.completed
    (by simp [receipt.inside])
  obtain ⟨keyEq,reqEq⟩ := Prod.mk.inj (Option.some.inj (tag.symm.trans receipt.tag))
  subst key q
  obtain ⟨who,msg,early⟩ := checked.first
  exact ⟨checked,who,msg,early,signedBy receipt.decoded early.1 (codec who)⟩

theorem atRow (directory : SharedSafety.Coherent (events xs))
    (ok : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (split : journal s xs = before ++ row :: after) :
    ∃ l x r left right u v t a req,
      Receipt d s xs before row after l x r left right u v t a req ∧
      SharedSafety.Secure xs l r t a.ticket.key req ∧
      ∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery := by
  obtain ⟨l,x,r,left,right,u,v,t,a,req,receipt⟩ :=
    WriterReceipt.atRow (Bool.and_eq_true_iff.mp ok).2 codec split
  exact ⟨l,x,r,left,right,u,v,t,a,req,receipt,secure directory ok codec receipt⟩

end SoraSwap.WriterKey
