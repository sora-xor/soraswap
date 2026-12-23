/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityLink
import SoraSwap.EventPrivacy

/-! The new receipts, scoped balance identifiers and execution metadata
remain local. A successful authorized response contains only two totals.
This interface models returned values, without observing timing. -/
namespace SoraSwap.QuantityPrivacy
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authentic Authority Evidence Verified review)
open MultiSigner (Step Directory ledger events)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State Asset)
open AssetEmission (Rules)
open EventIdentity (Index)
open EffectAudit (Permits batches expected)
open EventPrivacy (Grant Amounts amounts)
open CredentialGuard (Secure allUsers)

variable {n : Nat} {pop : Population}

def release (grant : Grant n) (a : Asset) (i : Fin n) (pin : Pin) (users : Directory)
    (r : Rules n) (d : Index n) (derive : CredentialBinding.Derive)
    (s : State n) (xs : List (Step pop n)) (allow : Permits n)
    (plans : QuantitySource.Directory) (e : Evidence) :=
  if grant a i && review pin users r d derive s xs allow plans e then
    EventPrivacy.read d r a i e.originals
  else none

variable {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {s : State n}
  {xs : List (Step pop n)} {allow : Permits n} {plans : QuantitySource.Directory}
  {e : Evidence} {u v : World} {actual : List Bytes} {grant : Grant n} {a : Asset} {i : Fin n}

theorem denied (no : grant a i = false ∨ review pin users r d derive s xs allow plans e = false) :
    release grant a i pin users r d derive s xs allow plans e = none := by
  rcases no with no | no <;> simp [release,no]

theorem authorized {q : Amounts} (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (backed : Ledger.Backed s) (native : Authentic auth e actual u v)
    (ok : release grant a i pin users r d derive s xs allow plans e = some q) :
    let js := expected allow (batches s (inputs xs))
    grant a i = true ∧ Verified auth pin entries users r d derive s xs allow plans e u v actual ∧
    Secure allUsers (events xs) ∧ CredentialBinding.Bound derive (events xs) ∧
    q = amounts a i js ∧ (ledger s xs).balance a i + q.debited = s.balance a i + q.credited ∧
    ∀ row ∈ js, row.2.asset = a →
      (KeyedAccounting.measured r.keys e.tables.final).balance a i + q.debited =
        (KeyedAccounting.measured r.keys e.tables.initial).balance a i + q.credited := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i yes
  obtain ⟨allowed,reviewed⟩ := Bool.and_eq_true_iff.mp yes
  have pass := QuantityCoverage.checked approved mapped backed native reviewed
  rw [EventPrivacy.exact pass.events] at ok
  cases ok
  refine ⟨allowed,pass,pass.events.credentials.1,pass.events.credentials.2,rfl,
    (pass.events.signed.accounts a).wallets i,?_⟩
  intro row mem same
  subst a
  exact (pass.events.conserved row mem).1.wallets i

/-- Vary all private data, including roots, policy and populations.
Only the decision to release and, on success, the two amounts matter. -/
theorem privateView {pop' : Population} {ys : List (Step pop' n)}
    {pin' : Pin} {s' : State n} {r' : Rules n} {d' : Index n} {us : Directory}
    {other : Evidence} {entries' : List AssetAccess.Entry} {p : Permits n}
    {otherAuth : Authority} {first last : World} {ysRaw : List Bytes}
    {alt : CredentialBinding.Derive} {choices : QuantitySource.Directory} {grant' : Grant n}
    (left : review pin users r d derive s xs allow plans e = true →
      Verified auth pin entries users r d derive s xs allow plans e u v actual)
    (right : review pin' us r' d' alt s' ys p choices other = true →
      Verified otherAuth pin' entries' us r' d' alt s' ys p choices other first last ysRaw)
    (same : grant a i = true → review pin users r d derive s xs allow plans e = true →
      amounts a i (expected allow (batches s (inputs xs))) =
        amounts a i (expected p (batches s' (inputs ys))))
    (decision : (grant a i && review pin users r d derive s xs allow plans e) =
      (grant' a i && review pin' us r' d' alt s' ys p choices other)) :
    release grant a i pin users r d derive s xs allow plans e =
      release grant' a i pin' us r' d' alt s' ys p choices other := by
  unfold release
  rw [← decision]
  split <;> try rfl
  rename_i yes
  obtain ⟨permit,ok⟩ := Bool.and_eq_true_iff.mp yes
  have altOk := (Bool.and_eq_true_iff.mp (decision.symm.trans yes)).2
  rw [EventPrivacy.exact (left ok).events,EventPrivacy.exact (right altOk).events,same permit ok]

theorem independent {q : Population} {other : CredentialBinding.Derive} {ys : List (Step q n)}
    (hashes : pop.sha = q.sha) (fields : pop.fields = q.fields)
    (observed : inputs xs = inputs ys)
    (secure : Secure allUsers (events xs) ↔ Secure allUsers (events ys))
    (pairs : CredentialBinding.Bound derive (events xs) ↔ CredentialBinding.Bound other (events ys)) :
    review pin users r d derive s xs allow plans e =
      review pin users r d other s ys allow plans e ∧
    release grant a i pin users r d derive s xs allow plans e =
      release grant a i pin users r d other s ys allow plans e := by
  simp only [release,review,EventPrivacy.independent hashes fields observed secure pairs,observed]
  exact ⟨trivial,rfl⟩

end SoraSwap.QuantityPrivacy
