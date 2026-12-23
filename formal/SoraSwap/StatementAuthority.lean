/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementMessage
import SoraSwap.SignatureReuse

/-!
Check a detached read authorization. A server supplies the current
audience, channel and clock. The reader supplies only a nonce and a
signature. Verification uses the enrolled public key, including for
balances with no debits in the audited history.
-/
namespace SoraSwap.StatementAuthority
open StateRoot (Word Bytes)
open SigningBoundary (Seed)
open StatementMessage (Claim encode)
open EdCurve (neutral)
open EdDelivery (verify Evidence)
open SignatureReuse (Collision)

structure Context where
  audience : Word
  channel : Word
  now : Nat

structure Request where
  nonce : Word
  signature : String

structure Attempt where
  context : Context
  request : Request

def key (pk : Seed) : Bool :=
  (EdDecode.decode pk).any fun a =>
    decide (a ≠ neutral ∧ EdAction.multiply a EdOrder.order = neutral)

def Public (pk : Seed) :=
  ∃ a, EdCurve.Valid a ∧ EdEncoding.pack a = pk ∧ a ≠ neutral ∧
    EdBinding.repeatPoint a EdOrder.order = neutral

variable {pk sk : Seed} {c d : Claim} {r q : Attempt}

theorem key_iff : key pk = true ↔ Public pk := by
  simp only [key,Option.any_eq_true,EdDecode.canonical,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨valid,eq⟩,ne,ok⟩
    rw [EdAction.correct valid _ (by decide +kernel)] at ok
    exact ⟨a,valid,eq,ne,ok⟩
  rintro ⟨a,valid,eq,ne,ok⟩
  exact ⟨a,⟨valid,eq⟩,ne,by rw [EdAction.correct valid _ (by decide +kernel),ok]⟩

theorem derived (ok : EdPublic.Conforms sk pk) : key pk = true :=
  key_iff.mpr ⟨EdPublic.point sk,EdPublic.valid sk,EdPublic.conforms.mp ok,EdPublic.nonzero sk,
    (EdBinding.exact_order sk _).mpr (Nat.dvd_refl _)⟩

theorem reject_identity : key (EdEncoding.pack neutral) = false := by
  cases h : EdDecode.decode (EdEncoding.pack neutral) with
  | none => simp [key,h]
  | some a =>
    have same := EdDecode.canonical.mpr
      (show EdCurve.Valid neutral ∧ EdEncoding.pack neutral = EdEncoding.pack neutral
        from ⟨EdCurve.neutral_valid,rfl⟩)
    cases Option.some.inj (h.symm.trans same)
    simp [key,same]

def matchesContext (c : Claim) (r : Attempt) :=
  decide (c.nonce = r.request.nonce ∧ c.audience = r.context.audience ∧
    c.channel = r.context.channel ∧ c.issued ≤ r.context.now ∧ r.context.now < c.expires)

def accepts (c : Claim) (r : Attempt) :=
  matchesContext c r && key c.publicKey && verify c.publicKey (encode c) r.request.signature

structure Authorized (c : Claim) (r : Attempt) : Prop where
  nonce : c.nonce = r.request.nonce
  audience : c.audience = r.context.audience
  channel : c.channel = r.context.channel
  active : c.issued ≤ r.context.now
  live : r.context.now < c.expires
  publicKey : Public c.publicKey
  signed : Evidence c.publicKey (encode c) r.request.signature

theorem accepts_iff : accepts c r = true ↔ Authorized c r := by
  simp only [accepts,matchesContext,Bool.and_eq_true,decide_eq_true_eq,key_iff,EdDelivery.verify_iff]
  constructor
  · rintro ⟨⟨⟨a,b,h,i,e⟩,k⟩,s⟩
    exact ⟨a,b,h,i,e,k,s⟩
  intro h
  exact ⟨⟨⟨h.nonce,h.audience,h.channel,h.active,h.live⟩,h.publicKey⟩,h.signed⟩

theorem substitution (ok : Authorized c r) (again : Authorized d q)
    (binding : EdPublic.Conforms sk c.publicKey) (same : d.publicKey = c.publicKey)
    (text : q.request.signature = r.request.signature) :
    c = d ∨ Collision c.publicKey (encode c) (encode d) r.request.signature := by
  have second := again.signed
  rw [same,text] at second
  exact (SignatureReuse.explain binding ok.signed second).imp_left StatementMessage.encode_inj

theorem separate {msg : Bytes} (ok : Authorized c r)
    (binding : EdPublic.Conforms sk c.publicKey)
    (distinct : encode c ≠ msg) (other : Evidence c.publicKey msg r.request.signature) :
    Collision c.publicKey (encode c) msg r.request.signature :=
  (SignatureReuse.explain binding ok.signed other).resolve_left distinct

theorem transaction (ok : Authorized c r) (binding : EdPublic.Conforms sk c.publicKey)
    (payload : Bytes) (other : Evidence c.publicKey (PayloadHash.signing payload) r.request.signature) :
    Collision c.publicKey (encode c) (PayloadHash.signing payload) r.request.signature :=
  separate ok binding (StatementMessage.not_transaction c payload) other

theorem http (ok : Authorized c r) (binding : EdPublic.Conforms sk c.publicKey)
    (sha : Bytes → Bytes) (req : CanonicalRequest.Request)
    (other : Evidence c.publicKey (CanonicalRequest.signed sha req) r.request.signature) :
    Collision c.publicKey (encode c) (CanonicalRequest.signed sha req) r.request.signature :=
  separate ok binding (StatementMessage.not_request c sha req) other

end SoraSwap.StatementAuthority
