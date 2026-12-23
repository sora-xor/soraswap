/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MutationConsent
import SoraSwap.SignerIsolation

/-!
What a joint observer of the console and trader can learn in the ideal
signature model. Account for every use of one secret under a single index,
including signatures outside this browser session. Count all calls reaching
the signer as releases, even when subsequent verification or submission fails.
-/
namespace SoraSwap.BrowserSignatures
open MutationConsent SignerIsolation
open Privacy (Draft reaches_signing)

variable {digest : Bytes → Bytes}

/-- The native verifier correspondence is required only when the key is
    reached. A denied request need not have a well-formed transaction. -/
structure Attempt (digest : Bytes → Bytes) where
  norm : String → String
  flags : Flags
  deployment : Deployment
  signer : Option Endpoint
  draft : Draft
  native : ∀ url, reachesKey norm flags deployment signer digest draft = some url →
    { e : Protocol.Exchange digest // e.draft = draft }

def Attempt.destination (a : Attempt digest) :=
  reachesKey a.norm a.flags a.deployment a.signer digest a.draft

def record (a : Attempt digest) : Option (Protocol.Exchange digest) :=
  match h : a.destination with
  | none => none
  | some url => some (a.native url h).val

theorem recorded {a : Attempt digest} {e : Protocol.Exchange digest} (seen : record a = some e) :
    e.draft = a.draft ∧ ∃ url, a.destination = some url ∧
      Allowed a.norm a.flags a.deployment a.signer a.draft.scope url := by
  unfold record at seen
  split at seen
  · contradiction
  · rename_i url used
    cases seen
    exact ⟨(a.native url used).property, url, used, (key_iff.mp used).1⟩

variable {w : World digest} {k : Nat} {m : Bytes}
  {other : List (Protocol.Exchange digest)} {attempts : List (Attempt digest)}

/-- HTTP signatures can be released freely on the modeled read routes.
    Every observable 32-byte-message signature still belongs to one of
    three categories. The reverse implication models the full release. -/
theorem observable
    (history : (w.history k).transactions = other ++ attempts.filterMap record)
    (size : m.length = 32) :
    Known w (.signature k m) ↔ w.exposedKey k ∨
      (∃ e ∈ other, m = e.draft.signingMessage) ∨
      ∃ a ∈ attempts, (∃ url, a.destination = some url) ∧ m = a.draft.signingMessage := by
  rw [signature_iff, history]
  constructor
  · rintro (exposed | ⟨r, _, msg⟩ | ⟨e, seen, equal⟩)
    · exact .inl exposed
    · have long := Protocol.separate_domains r.network r.target r.networkSize
      rw [← msg, size] at long
      omega
    · rcases List.mem_append.mp seen with old | fresh
      · exact .inr (.inl ⟨e, old, equal⟩)
      obtain ⟨a, member, output⟩ := List.mem_filterMap.mp fresh
      obtain ⟨same, url, issued, _⟩ := recorded output
      exact .inr (.inr ⟨a, member, ⟨url, issued⟩, same ▸ equal⟩)
  · rintro (exposed | ⟨e, old, equal⟩ | ⟨a, member, ⟨url, issued⟩, equal⟩)
    · exact .inl exposed
    · exact .inr (.inr ⟨e, List.mem_append_left _ old, equal⟩)
    · have out : record a = some (a.native url issued).val := by
        unfold record
        split <;> grind
      exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_filterMap.mpr ⟨a, member, out⟩),
        by rw [(a.native url issued).property, equal]⟩)

def enabled (a : Attempt digest) :=
  Projection.permits a.flags (a.norm a.draft.scope.requestedEnv)

theorem disabled_record {a : Attempt digest} (off : enabled a = false) : record a = none := by
  cases seen : record a with
  | none => rfl
  | some e =>
    obtain ⟨_, _, _, allow⟩ := recorded seen
    have on : enabled a := (permitted ..).mpr allow.2.2.2.2
    simp [off] at on

theorem filter_disabled (xs : List (Attempt digest)) :
    (xs.filter enabled).filterMap record = xs.filterMap record := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases choice : enabled a with
    | false => simp [choice, disabled_record choice, ih]
    | true => cases h : record a <;> simp [choice, h, ih]

/-- Even if the HTTP traffic, other signers and all passwords change,
    removing, replacing or inserting disabled attempts has no effect on
    observable transaction signatures. A pre-existing one may be replayed. -/
theorem independent {v : World digest} {changed : List (Attempt digest)}
    (left : (w.history k).transactions = other ++ attempts.filterMap record)
    (right : (v.history k).transactions = other ++ changed.filterMap record)
    (same : attempts.filter enabled = changed.filter enabled)
    (exposure : w.exposedKey k ↔ v.exposedKey k) (size : m.length = 32) :
    Known w (.signature k m) ↔ Known v (.signature k m) := by
  rw [← filter_disabled, same, filter_disabled] at left
  rw [observable left size, observable right size, exposure]

/-- A new signature under an unexposed key has a single witness for
    permission, endpoint, native network, account, code, arguments and
    payload. Distinct payloads with equal digest remain explicit. -/
theorem origin {payload : Bytes} (size : (digest payload).length = 32)
    (history : (w.history k).transactions = other ++ attempts.filterMap record)
    (safe : ¬w.exposedKey k)
    (fresh : ∀ e ∈ other, digest payload ≠ e.draft.signingMessage)
    (known : Known w (.signature k (digest payload))) :
    ∃ a ∈ attempts, ∃ url e, record a = some e ∧ e.draft = a.draft ∧
      Allowed a.norm a.flags a.deployment a.signer a.draft.scope url ∧
      (∀ cfg, a.signer = some cfg → url.origin = cfg.origin) ∧
      a.draft.scope.account = e.selected ∧ a.draft.scope.network = e.nativeNetwork ∧
      e.keyBound ∧ e.feeValid ∧ e.code = e.artifact ∧ e.canonical = e.arguments ∧
      a.draft.beforeSign < a.draft.expires ∧ digest payload = digest a.draft.payload ∧
      (payload = e.localPayload ∨
        (payload ≠ e.localPayload ∧ digest payload = digest e.localPayload)) := by
  have own := own_signature safe known
  obtain ⟨e, seen, _, _, _, _, account, network, key, fee, code, args, live, eq, same⟩ :=
    Protocol.transaction_origin payload size own
  rw [history] at seen
  rcases List.mem_append.mp seen with old | recent
  · have msg := ((reaches_signing _ _).mp e.reached).2.2.1
    exact (fresh e old (eq.trans msg.symm)).elim
  obtain ⟨a, member, out⟩ := List.mem_filterMap.mp recent
  obtain ⟨draft, url, _, allowed⟩ := recorded out
  refine ⟨a, member, url, e, out, draft, allowed, ?_, draft ▸ account, draft ▸ network,
    key, fee, code, args, draft ▸ live, draft ▸ eq, same⟩
  intro cfg retained
  have gate := dispatched.mpr allowed
  rw [retained] at gate
  exact configured_origin gate

end SoraSwap.BrowserSignatures
