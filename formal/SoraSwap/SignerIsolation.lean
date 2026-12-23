/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Submission

/-!
Multiple users in the ideal signature model. Indices identify distinct
secret values, not account names, paths or environments. All uses of the
same private key must share one index and one history. Password indices
are separate and may be shared. Publicly observable values are drawn
from the projections in Privacy.Source.
-/
namespace SoraSwap.SignerIsolation
open Privacy.Source
abbrev Bytes := List UInt8

structure World (digest : Bytes → Bytes) where
  history : Nat → Protocol.History digest
  exposedKey : Nat → Prop
  exposedPassword : Nat → Prop

inductive Item where
  | data (value : Bytes)
  | key (id : Nat)
  | password (id : Nat)
  | signature (id : Nat) (message : Bytes)
  | pair (x y : Item)

def label (k p : Nat) : Protocol.Term → Item
  | .plain b => .data b
  | .key => .key k
  | .password => .password p
  | .signature m => .signature k m
  | .pair x y => .pair (label k p x) (label k p y)

variable {digest : Bytes → Bytes}

/-- Pool observations and compromised credentials, and allow arbitrary
    signatures under every key the observer can obtain. -/
inductive Known (w : World digest) : Item → Prop
  | data (b : Bytes) : Known w (.data b)
  | leakKey (k : Nat) (exposed : w.exposedKey k) : Known w (.key k)
  | leakPassword (p : Nat) (exposed : w.exposedPassword p) : Known w (.password p)
  | observe (k p : Nat) (name : String) (input : Input) (value : Protocol.Term)
      (listed : (name, input) ∈ Privacy.publicFields ++ Privacy.wireFields)
      (projected : Protocol.Release (w.history k) input value) : Known w (label k p value)
  | pair {x y} (left : Known w x) (right : Known w y) : Known w (.pair x y)
  | left {x y} (pair : Known w (.pair x y)) : Known w x
  | right {x y} (pair : Known w (.pair x y)) : Known w y
  | sign {k} (m : Bytes) (key : Known w (.key k)) : Known w (.signature k m)
  | readMessage {k m} (sig : Known w (.signature k m)) : Known w (.data m)

/-- Preserve the target's secret and signatures. Other principals' ideal
    atoms are replaced by ordinary data. Pairing and projection commute
    with this operation, even for pairs assembled from unrelated traces. -/
def focus (target : Nat) : Item → Protocol.Term
  | .data b => .plain b
  | .key k => if k = target then .key else .plain []
  | .signature k m => if k = target then .signature m else .plain []
  | .password _ => .plain []
  | .pair x y => .pair (focus target x) (focus target y)

variable {w : World digest} {k p : Nat} {item : Item}

theorem isolate (safe : ¬ w.exposedKey k) (h : Known w item) :
    Protocol.Known (w.history k) (focus k item) := by
  induction h with
  | data b => exact .data b
  | leakKey other leaked =>
    have diff : other ≠ k := by rintro rfl; exact safe leaked
    simp only [focus, ite_eq_right diff]
    exact .data _
  | leakPassword => exact .data _
  | observe other password name input value listed fromField =>
    by_cases same : other = k
    · subst other
      have original := Protocol.Known.observe name input value listed fromField
      cases fromField <;> simp [label, focus] at * <;>
        first | exact original | exact Protocol.Known.data _
    · cases fromField <;> simp [label, focus, same] <;> exact Protocol.Known.data _
  | pair _ _ x y => exact .pair x y
  | left _ pair => exact .left pair
  | right _ pair => exact .right pair
  | @sign other msg _ ih =>
    by_cases same : other = k
    · simp [focus, same] at ih ⊢
      exact .sign msg ih
    · simp [focus, same]
      exact .data _
  | readMessage => exact .data _

private def PasswordsExposed (w : World digest) : Item → Prop
  | .password id => w.exposedPassword id
  | .pair x y => PasswordsExposed w x ∧ PasswordsExposed w y
  | _ => True

private theorem passwords (h : Known w item) : PasswordsExposed w item := by
  induction h with
  | leakPassword _ leaked => exact leaked
  | observe signer password name input value listed projected =>
    have original := Protocol.Known.observe name input value listed projected
    cases projected with
    | credentials => exact False.elim ((Protocol.secrecy _).2 original)
    | _ => trivial
  | pair _ _ x y => exact ⟨x, y⟩
  | left _ ih => exact ih.1
  | right _ ih => exact ih.2
  | _ => trivial

/-- Exact characterization. No restriction is placed on the number of
    other compromised keys or on the exposure of the other credential type. -/
theorem key_iff : Known w (.key k) ↔ w.exposedKey k := by
  refine ⟨fun known => Classical.byContradiction fun safe => ?_, .leakKey k⟩
  have impossible := isolate safe known
  simp [focus] at impossible
  exact (Protocol.secrecy _).1 impossible

theorem password_iff : Known w (.password p) ↔ w.exposedPassword p :=
  ⟨fun known => passwords known, .leakPassword p⟩

theorem own_signature {m : Bytes} (safe : ¬ w.exposedKey k)
    (known : Known w (.signature k m)) :
    Protocol.Known (w.history k) (.signature m) := by
  simpa [focus] using isolate safe known

/-- Exact forgery boundary for ideal signatures. The reverse implication
    checks that both kinds of signatures really occur in the wire fields. -/
theorem signature_iff (m : Bytes) :
    Known w (.signature k m) ↔ w.exposedKey k ∨
      (∃ r ∈ (w.history k).requests, m = Privacy.message r.network r.target) ∨
      (∃ e ∈ (w.history k).transactions, m = e.draft.signingMessage) := by
  constructor
  · intro h
    by_cases compromised : w.exposedKey k
    · exact .inl compromised
    · exact .inr (Protocol.closure (own_signature compromised h))
  · rintro (leaked | ⟨r, seen, rfl⟩ | ⟨e, seen, rfl⟩)
    · exact .sign _ (.leakKey _ leaked)
    · exact .observe k 0 "X-Iroha-Signature" .requestSignature _ (by decide)
        (.request r seen)
    · exact .observe k 0 "signature_b64" .transactionSignature _ (by decide)
        (.transaction e seen)

/-- Holding one key's exposure and transcript fixed, any changes to the
    other users' traces, exposed keys or exposed passwords leave the set
    of obtainable signatures for the selected key unchanged. -/
theorem independent {other : World digest} (same : w.history k = other.history k)
    (exposure : w.exposedKey k ↔ other.exposedKey k) (m : Bytes) :
    Known w (.signature k m) ↔ Known other (.signature k m) := by
  rw [signature_iff, signature_iff, same, exposure]

theorem request_origin (safe : ¬ w.exposedKey k) (network target : Bytes)
    (size : network.length = 32)
    (known : Known w (.signature k (Privacy.message network target))) :
    ∃ r ∈ (w.history k).requests, network = r.network ∧ target = r.target ∧
      r.scope.Bound ∧ r.scope.requestedEnv ≠ "" ∧ r.outbound = r.scope.account :=
  Protocol.request_origin _ _ size (own_signature safe known)

/-- Even a valid signature by a different principal on an identical body
    cannot stand in for the selected signer. A replay of the same signer's
    original submission is still allowed, as is a collision of body digests. -/
theorem submission_origin {c : Submission.Codec} {sha : Bytes → Bytes}
    (safe : ¬ w.exposedKey k) (events : List (Submission.Event c digest))
    (extra : List (Protocol.Exchange digest))
    (recorded : w.history k = Submission.transcript sha events extra)
    (r : CanonicalRequest.Accepted) (sig : String)
    (path : r.val.path = Submission.callPath)
    (present : c.fields r.val.body "signature_b64" = some sig)
    (known : Known w (.signature k (CanonicalRequest.signed sha r.val))) :
    (∃ event ∈ events, r.val.body ≠ event.request.val.body ∧
      sha r.val.body = sha event.request.val.body) ∨
    ∃ s, Submission.Event.submit s ∈ events ∧ Submission.Bound r.val sig s := by
  have localSig := own_signature safe known
  rw [recorded] at localSig
  exact Submission.submission_origin events extra r sig path present localSig

end SoraSwap.SignerIsolation
