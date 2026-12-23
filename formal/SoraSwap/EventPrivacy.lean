/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventCoverage

/-! A caller-specific statement exposes only two gross amounts. The native
authority, complete observations and caller-specific access decision must
be obtained independently of the submitted evidence. -/
namespace SoraSwap.EventPrivacy
open StateRoot (Bytes)
open EventCoverage (Authority Evidence Authentic Verified review)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open AssetEmission (Rules)
open EventIdentity (Index)
open MultiSigner (Directory Step ledger events)
open SignerTimeline (Population)
open CredentialGuard (Secure allUsers)
open SignerAudit (inputs Input)
open Ledger (State Asset Op debit credit)
open EffectAudit (Permits batches expected)

variable {n : Nat} {pop : Population}

structure Amounts where
  debited : Nat
  credited : Nat
  deriving DecidableEq

def total (a : Asset) (i : Fin n) (ops : List (Op n)) : Amounts :=
  ⟨(ops.map fun o => if o.asset = a then debit i o.action else 0).sum,
   (ops.map fun o => if o.asset = a then credit i o.action else 0).sum⟩

def read (d : Index n) (r : Rules n) (a : Asset) (i : Fin n) (originals : List Bytes) := do
  let rows ← EventProjection.project EventWire.decode 0 originals
  let ops ← EventIdentity.decode d r.resolve rows
  return total a i ops

abbrev Grant (n : Nat) := Asset → Fin n → Bool

def release (grant : Grant n) (a : Asset) (i : Fin n) (strict : Bool)
    (pin : Pin) (users : Directory) (r : Rules n) (d : Index n)
    (derive : CredentialBinding.Derive) (s : State n) (xs : List (Step pop n))
    (allow : Permits n) (e : Evidence) :=
  if grant a i && review strict pin users r d derive s xs allow e then
    read d r a i e.originals
  else none

variable {auth : Authority} {strict : Bool} {pin : Pin} {entries : List AssetAccess.Entry}
  {users : Directory} {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive}
  {s : State n} {xs : List (Step pop n)} {allow : Permits n} {e : Evidence}
  {u v : World} {actual : List Bytes} {grant : Grant n} {a : Asset} {i : Fin n}

def amounts (a : Asset) (i : Fin n) (js : AssetHistory.Journal n) : Amounts :=
  ⟨AssetHistory.total a (debit i) js,AssetHistory.total a (credit i) js⟩

theorem exact (pass : Verified auth strict pin entries users r d derive s xs allow e u v actual) :
    read d r a i e.originals = some (amounts a i (expected allow (batches s (inputs xs)))) := by
  obtain ⟨rows,seen⟩ := pass.observed
  simp only [read,pass.complete.2,seen.original,seen.decoded,bind,pure,Option.bind_some]
  simp [total,amounts,AssetHistory.total,List.map_map,Function.comp_def]

theorem denied (no : grant a i = false) :
    release grant a i strict pin users r d derive s xs allow e = none := by
  simp [release,no]

theorem authorized {q : Amounts} (approved : AssetAccess.approved entries)
    (mapped : AssetTrace.Mapped entries (MultiSigner.invocations xs))
    (backed : Ledger.Backed s) (native : Authentic auth e actual u v)
    (ok : release grant a i strict pin users r d derive s xs allow e = some q) :
    let js := expected allow (batches s (inputs xs))
    grant a i = true ∧ Secure allUsers (events xs) ∧ CredentialBinding.Bound derive (events xs) ∧
    q = amounts a i js ∧ (ledger s xs).balance a i + q.debited = s.balance a i + q.credited ∧
    ∀ row ∈ js, row.2.asset = a →
      (KeyedAccounting.measured r.keys e.tables.final).balance a i + q.debited =
        (KeyedAccounting.measured r.keys e.tables.initial).balance a i + q.credited := by
  unfold release at ok
  split at ok <;> try contradiction
  rename_i yes
  obtain ⟨allowed,reviewed⟩ := Bool.and_eq_true_iff.mp yes
  have pass := EventCoverage.checked approved mapped backed native reviewed
  rw [exact pass] at ok
  cases ok
  refine ⟨allowed,pass.credentials.1,pass.credentials.2,rfl,(pass.signed.accounts a).wallets i,?_⟩
  intro row mem same
  subst a
  exact (pass.conserved row mem).1.wallets i

/-- No commitment, peer identifier, credential, position or ordering
information is included in this result. Successful reviews with identical
local gross amounts and the same authorization decision give equal replies. -/
theorem privateView {pop' : Population} {ys : List (Step pop' n)}
    {pin' : Pin} {s' : State n} {r' : Rules n} {d' : Index n} {us : Directory}
    {other : Evidence} {entries' : List AssetAccess.Entry} {p : Permits n}
    {otherAuth : Authority} {first last : World} {ysRaw : List Bytes}
    {alt : CredentialBinding.Derive} {mode : Bool} {grant' : Grant n}
    (left : Verified auth strict pin entries users r d derive s xs allow e u v actual)
    (right : Verified otherAuth mode pin' entries' us r' d' alt s' ys p other first last ysRaw)
    (l : review strict pin users r d derive s xs allow e = true)
    (h : review mode pin' us r' d' alt s' ys p other = true)
    (same : amounts a i (expected allow (batches s (inputs xs))) =
      amounts a i (expected p (batches s' (inputs ys))))
    (permitted : grant a i = grant' a i) :
    release grant a i strict pin users r d derive s xs allow e =
      release grant' a i mode pin' us r' d' alt s' ys p other := by
  simp only [release,l,h,permitted,exact left,exact right,same]

def calls (ys : List (Input n)) :=
  ys.filterMap fun y => match y with
    | .invoke x => some x.inv
    | _ => none

theorem ordered (xs : List (Step pop n)) : calls (inputs xs) = MultiSigner.invocations xs := by
  induction xs with
  | nil => rfl
  | cons y tail ih =>
    cases y with
    | invoke x => exact congrArg (x.inv :: ·) ih
    | observe event =>
      cases event with
      | send k j => cases j <;> exact ih
      | _ => exact ih

/-- Even the acceptance bit is unchanged across private signer histories
when the projected calls, hash and field functions, credential guard and
key-pair binding verdicts coincide. -/
theorem independent {q : Population} {other : CredentialBinding.Derive} {ys : List (Step q n)}
    (hashes : pop.sha = q.sha) (fields : pop.fields = q.fields)
    (observed : inputs xs = inputs ys)
    (secure : Secure allUsers (events xs) ↔ Secure allUsers (events ys))
    (pairs : CredentialBinding.Bound derive (events xs) ↔ CredentialBinding.Bound other (events ys)) :
    review strict pin users r d derive s xs allow e =
      review strict pin users r d other s ys allow e := by
  have state : ledger s xs = ledger s ys := by
    rw [ledger,ledger,← ordered,← ordered,observed]
  simp only [review,EffectAudit.independent hashes fields observed,CredentialBinding.same secure pairs,
    observed,fields,state]

end SoraSwap.EventPrivacy
