/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialGuard

/-!
A stricter offline check over a complete signer history. Private key
material is an input only at the signer. The verdict is a single bit.
Derivation is a fixed function supplied by the model. No cryptographic
property of this function, including injectivity, is assumed here.
-/
namespace SoraSwap.CredentialBinding

open SignerTimeline (Population Event)
open SigningBoundary (Seed)
open SigningKeys.Projection (parse)
open CredentialGuard (allUsers passed Secure Contains)
open SignedCalls (Context Sent)
open SharedObserver (Before)
open SharedSafety (Coherent Active)

abbrev Derive := Seed → Seed

variable {p : Population} {derive : Derive} {c : Context}
  {es fs : List (Event p)} {k j : Nat}

/-- For a submitted call use both configured strings, parsed under their
    respective roles. This predicate does not export either decoded value. -/
def matchesPair (derive : Derive) (secret verification : String) : Bool :=
  (parse .secret secret).any fun sk => parse .verification verification == some (derive sk)

theorem matches_iff {secret verification : String} :
    matchesPair derive secret verification = true ↔
      ∃ sk, parse .secret secret = some sk ∧ parse .verification verification = some (derive sk) := by
  simp only [matchesPair,Option.any_eq_true,beq_iff_eq]

theorem configured (s : Sent c) :
    matchesPair derive s.call.secret s.call.pub = true ↔ c.pk = derive c.sk := by
  rw [matches_iff]
  constructor
  · rintro ⟨sk,parsed,bound⟩
    rw [s.secret] at parsed
    cases parsed
    exact Option.some.inj (s.controller.symm.trans bound)
  · exact fun eq => ⟨_,s.secret,s.controller.trans (congrArg some eq)⟩

theorem encoded (sk pk : Seed) (a b : Bool) :
    matchesPair derive (SigningKeys.encode .secret a sk)
      (SigningKeys.encode .verification b pk) = true ↔ pk = derive sk := by
  simp only [matchesPair,SigningKeys.parse_encode,Option.any_some,beq_iff_eq,Option.some.injEq]

/-- Other HTTP traffic has no call payload to decode. Detached signatures
    have no HTTP header. In both cases check the local profile directly. -/
def sent (derive : Derive) (e : BrowserSubmission.Event c) : Bool :=
  match e.project with
  | .call s => matchesPair derive s.call.secret s.call.pub
  | .other _ => decide (c.pk = derive c.sk)

def binding (derive : Derive) : Event p → Bool
  | .send _ e => sent derive e
  | .detached i _ => decide (p.verification i = derive (p.secret i))
  | .exposeKey _ | .exposePassword _ => true

def accept (derive : Derive) (es : List (Event p)) :=
  passed allUsers es && es.all (binding derive)

theorem sent_iff (e : BrowserSubmission.Event c) :
    sent derive e = true ↔ c.pk = derive c.sk := by
  rw [sent]
  cases e.project with
  | call s => exact configured s
  | other => simp

def Uses (es : List (Event p)) (i : Nat) : Prop :=
  (∃ e, Event.send i e ∈ es) ∨ (∃ x, Event.detached i x ∈ es)

def Bound (derive : Derive) (es : List (Event p)) : Prop :=
  ∀ i, Uses es i → p.verification i = derive (p.secret i)

theorem bindings :
    es.all (binding derive) = true ↔ Bound derive es := by
  rw [List.all_eq_true]
  constructor
  · intro ok i use
    rcases use with ⟨e,mem⟩ | ⟨x,mem⟩
    · exact (sent_iff e).mp (ok _ mem)
    · exact of_decide_eq_true (ok (.detached i x) mem)
  · intro ok e mem
    cases e with
    | send i a => exact (sent_iff a).mpr (ok i (.inl ⟨a,mem⟩))
    | detached i x => exact decide_eq_true (ok i (.inr ⟨x,mem⟩))
    | exposeKey | exposePassword => rfl

theorem accept_iff :
    accept derive es = true ↔ Secure allUsers es ∧ Bound derive es := by
  rw [accept,Bool.and_eq_true,CredentialGuard.all_iff,bindings]

theorem active (ok : accept derive es = true) (hit : Active es k) :
    p.verification k = derive (p.secret k) := by
  obtain ⟨secure,pairs⟩ := accept_iff.mp ok
  rcases hit with leak | use
  · have good := (CredentialGuard.all_iff.mpr secure)
    exact (Bool.false_ne_true ((CredentialGuard.refused_iff.mpr
      (.inl ⟨k,leak,rfl⟩)).symm.trans good)).elim
  · exact pairs k (.inl use)

theorem coherent (ok : accept derive es = true) : Coherent es := by
  intro i left j right same
  rw [active ok left,active ok right,show p.secret i = p.secret j from same]

theorem failure :
    accept derive es = false ↔ (∃ i, Event.exposeKey i ∈ es) ∨
      (∃ id, Event.exposePassword id ∈ es) ∨
      (∃ i, Uses es i ∧ p.verification i ≠ derive (p.secret i)) := by
  rw [accept,Bool.and_eq_false_iff,CredentialGuard.refused_iff,
    Bool.eq_false_iff,ne_eq,bindings]
  simp only [allUsers,and_true,Bound,Classical.not_forall,exists_prop,or_assoc,ne_eq]

theorem append (es fs : List (Event p)) :
    accept derive (es ++ fs) = (accept derive es && accept derive fs) := by
  simp only [accept,CredentialGuard.append,List.all_append]
  ac_rfl

theorem persists (no : accept derive es = false) :
    accept derive (es ++ fs) = false := by
  rw [append,no,Bool.false_and]

theorem before (ok : accept derive es = true) (i : Nat) :
    accept derive (es.take i) = true := by
  have both : accept derive (es.take i ++ es.drop i) = true := by rwa [List.take_append_drop]
  rw [append] at both
  exact (Bool.and_eq_true_iff.mp both).1

/-- The bit is independent of traffic counts, message values and profile
    names at fixed knowledge and key-binding verdicts. -/
theorem same {q : Population} {other : Derive} {ys : List (Event q)}
    (secure : Secure allUsers es ↔ Secure allUsers ys)
    (pairs : Bound derive es ↔ Bound other ys) :
    accept derive es = accept other ys := by
  rw [Bool.eq_iff_iff,accept_iff,accept_iff,secure,pairs]

/-- The transaction and the canonical HTTP request are bound to the
    same decoded key pair. All evidence remains private. -/
structure Confirmed (derive : Derive) (s : Sent c) (sig : String) : Prop where
  secret : parse .secret s.call.secret = some c.sk
  publicKey : parse .verification s.call.pub = some (derive c.sk)
  profile : c.pk = derive c.sk
  body : ∃ text, c.fields s.req.body "public_key_hex" = some text ∧
    SigningKeys.Projection.decode text.toList = some (derive c.sk).val
  header : SignatureEncoding.decode s.wire.headers.publicKey = some (derive c.sk).val
  field : c.fields s.req.body "signature_b64" = some sig
  inner : DetachedSigning.Attested s.tx c.sk (derive c.sk)
    (DetachedSigning.Projection.digest c.blake s.exchange.localPayload) sig
  outer : DetachedSigning.Attested s.http c.sk (derive c.sk)
    (CanonicalRequest.signed c.sha s.req) s.wire.headers.signature
  distinct : DetachedSigning.Projection.digest c.blake s.exchange.localPayload ≠
    CanonicalRequest.signed c.sha s.req

theorem confirmed {s : Sent c} {sig : String} (bound : c.pk = derive c.sk)
    (proof : s.Evidence sig) : Confirmed derive s sig := by
  refine ⟨s.secret,?_,bound,?_,?_,proof.signature,?_,?_,proof.distinct⟩
  · rw [← bound]; exact s.controller
  · rw [← bound]; exact proof.controller
  · rw [← bound]; exact proof.headerKey
  · rw [← bound]; exact proof.inner
  · rw [← bound]; exact proof.outer

theorem browser (ok : accept derive es = true)
    {d : BrowserSubmission.Delivery (p.context k)} (mem : Event.send k (.browser d) ∈ es)
    {sig : String} (sentOK : BrowserSubmission.Bound d sig) :
    Confirmed derive d.sent sig :=
  confirmed (active ok (.inr ⟨_,mem⟩)) sentOK.evidence

end SoraSwap.CredentialBinding
