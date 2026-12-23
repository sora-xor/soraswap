/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BrowserSubmission
import SoraSwap.SignedHistory

/-!
Relate committed principal movements to the estimated browser path.
The host supplies the tag, the address resolution and a complete history
for the key. A prior or concurrent signer can release the same request.
Do not assume exclusive use of a key or that signatures are single-use.
-/
namespace SoraSwap.BrowserHistory

open AssetAccess AssetTrace SignedHistory
open CanonicalRequest (Accepted)
open SignedCalls (Context Sent)
open BrowserSubmission (Delivery Input Bound)
open Ledger (State debit credit)

variable {n : Nat} {c : Context}
  {ch : Channel c} {events : List (BrowserSubmission.Event c)}
  {e : Entry} {r : Accepted} {entries : List Entry}
  {s : State n} {xs : List (Call n)}

/-- A release outside the estimated path, including an earlier submission
    that could be replayed. Other unrelated calls may still use the key. -/
def Elsewhere (events : List (BrowserSubmission.Event c)) (r : Accepted) : Prop :=
  ∃ sent : Sent c, .other (.call sent) ∈ events ∧ r.val = sent.req ∧
    ∃ sig, sent.Evidence sig

def FromBrowser (ch : Channel c) (events : List (BrowserSubmission.Event c))
    (e : Entry) (r : Accepted) : Prop :=
  ∃ d : Delivery c, .browser d ∈ events ∧ r.val = d.sent.req ∧
    d.exchange.selected = ch.account ∧
    c.fields r.val.body "payload" = d.prep.payload ∧
    ∃ sig moduleName, Bound d sig ∧
      ch.resolve d.prep.stable.target.address = some moduleName ∧
      e.name = moduleName ++ "." ++ d.prep.stable.target.entrypoint

def Explained (ch : Channel c) (events : List (BrowserSubmission.Event c))
    (e : Entry) (r : Accepted) : Prop :=
  ch.world.exposedKey ch.key ∨ Collision ch r ∨ Elsewhere events r ∨ FromBrowser ch events e r

theorem explain (history : ch.events = events.map BrowserSubmission.Event.project)
    (proof : ch.world.exposedKey ch.key ∨ Collision ch r ∨ Origin ch e r) :
    Explained ch events e r := by
  rcases proof with exposed | hit |
    ⟨sent,seen,req,account,_,_,sig,address,name,method,evidence,target,entry,lookup,root⟩
  · exact .inl exposed
  · exact .inr (.inl hit)
  rw [history] at seen
  obtain ⟨event,mem,eq⟩ := List.mem_map.mp seen
  refine .inr (.inr ?_)
  cases event with
  | other other =>
    change other = _ at eq
    subst other
    exact .inl ⟨sent,mem,req,sig,evidence⟩
  | browser d =>
    have eq' : d.sent = sent := SignedCalls.Event.call.inj eq
    subst sent
    have proof : Bound d sig := BrowserSubmission.bound evidence
    change some d.prep.target.address = some address at target
    change some d.prep.target.entrypoint = some method at entry
    refine .inr ⟨d,mem,req,account,req ▸ ?_,sig,name,proof,?_,?_⟩
    · exact proof.payload
    · rw [proof.budget.1, Option.some.inj target, lookup]
    · rw [proof.budget.1, Option.some.inj entry, root]

/-- Recover one real debit even if receipts and credits are interleaved
    with other calls. The signed account can differ from the payer. -/
def Loss (entries : List Entry) (ch : Channel c) (events : List (BrowserSubmission.Event c))
    (s : State n) (xs : List (Call n)) : Prop :=
  ∀ a i, (execute s (xs.map Call.inv)).balance a i + amount false true a i (log s xs) <
      s.balance a i →
    ∃ row ∈ log s xs, ∃ r, row.tag = some r ∧ row.op.asset = a ∧
      credit i row.op.action < debit i row.op.action ∧ Attributed entries row.entry row.op ∧
      Explained ch events row.entry r

theorem loss (history : ch.events = events.map BrowserSubmission.Event.project)
    (h : SignedHistory.Loss entries ch s xs) : Loss entries ch events s xs := by
  intro a i drop
  obtain ⟨row,mem,r,tag,asset,less,attributed,proof⟩ := h a i drop
  exact ⟨row,mem,r,tag,asset,less,attributed,explain history proof⟩

/-- With the flag off throughout the relevant browser attempts, losses
    cannot exceed other outgoing payments unless the key was exposed,
    a digest collided or another signing run released that request.
    These exclusions are needed only for tagged debits of this account. -/
theorem disabled (h : Loss entries ch events s xs) (a i)
    (safe : ¬ ch.world.exposedKey ch.key)
    (fresh : ∀ row ∈ log s xs, ∀ r, row.tag = some r → row.op.asset = a →
      credit i row.op.action < debit i row.op.action →
      ¬ Collision ch r ∧ ¬ Elsewhere events r)
    (attempts : List (Input c))
    (covered : ∀ d, .browser d ∈ events → d.input ∈ attempts)
    (off : ∀ input ∈ attempts, BrowserSignatures.enabled input.attempt = false) :
    s.balance a i ≤ (execute s (xs.map Call.inv)).balance a i +
      amount false true a i (log s xs) := by
  apply Nat.le_of_not_lt
  intro drop
  obtain ⟨row,mem,r,tag,asset,less,_,why⟩ := h a i drop
  obtain ⟨distinct,unique⟩ := fresh row mem r tag asset less
  obtain ⟨d,seen,_⟩ := ((why.resolve_left safe).resolve_left distinct).resolve_left unique
  have ok := d.success
  rw [BrowserSubmission.disabled (off d.input (covered d seen))] at ok
  contradiction

def Checked (entries : List Entry) : Prop :=
  ∀ {n c} (ch : Channel c) (events : List (BrowserSubmission.Event c))
      (s : State n) (xs : List (Call n)),
    ch.events = events.map BrowserSubmission.Event.project →
    Mapped entries (xs.map Call.inv) → Tagged ch xs →
    Loss entries ch events s xs ∧
    ∀ row ∈ log s xs, Attributed entries row.entry row.op ∧
      ∀ r, row.tag = some r → Explained ch events row.entry r

theorem checked (pass : approved entries) : Checked entries := by
  intro n c ch events s xs history mapped tagged
  obtain ⟨_,bound,_,record⟩ := SignedHistory.checked pass ch s xs mapped tagged
  refine ⟨loss history bound, ?_⟩
  intro row mem
  obtain ⟨approved,_,proof⟩ := record row mem
  exact ⟨approved,fun r tag => explain history (proof r tag)⟩

end SoraSwap.BrowserHistory
