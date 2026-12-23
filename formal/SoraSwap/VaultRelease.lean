/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.VaultExecution

/-!
Claim availability for the source-checked VaultExecution projection, under
its configuration, lookup and atomic execution assumptions. Host admission
may change on every call. Availability concerns an attempted claim at a
given block height. It makes no assumption about scheduler fairness.
-/
namespace SoraSwap.VaultRelease
open Vault
open VaultExecution (Call History commit)
open VaultExecution.Projection (execute)

variable {n m : Nat} {c : Config n} {s t u : State n m} {auth : Ledger.Admit n}
  {e : Event n m} {a : Fin n} {id : Fin m} {r : Request n} {q : Nat}

/-- Backing alone does not imply registration in the abstract ledger.
    The first successful deposit supplies evidence of registration. -/
structure Valid (c : Config n) (s : State n m) : Prop where
  sound : Sound c s
  registered : 0 < s.assets + s.pending → s.ledger.policy c.underlying ≠ .absent

theorem Valid.initial {l : Ledger.State n} (backed : Ledger.Backed l)
    (fresh : l.supply c.share = 0) (slot : Nat) :
    Valid c (Vault.initial (m := m) c l slot) :=
  ⟨initial_sound backed fresh slot, by simp [Vault.initial]⟩

private theorem transferred {l out : Ledger.State n} {coin : Ledger.Asset} {b : Fin n}
    (paid : Ledger.step auth l ⟨coin, .transfer a b q⟩ = some out) :
    out.policy coin ≠ .absent := by
  rw [Ledger.transfer_policy paid]
  intro absent
  simp [Ledger.step, Ledger.allowed, absent] at paid

theorem Valid.step (valid : Valid c s) (h : Step c auth s e t) : Valid c t := by
  refine ⟨preserves valid.sound h, ?_⟩
  cases h with
  | deposit _ _ _ out _ _ paid minted =>
    intro _
    change out.policy c.underlying ≠ .absent
    rw [(Ledger.frame minted c.underlying c.distinct).1]
    exact transferred paid
  | request _ _ _ out _ positive enough _ burned =>
    intro _
    change out.policy c.underlying ≠ .absent
    rw [(Ledger.frame burned c.underlying c.distinct).1]
    exact valid.registered (by rw [valid.sound.oneToOne]; omega)
  | claim _ _ _ _ _ _ _ paid => exact fun _ => transferred paid
  | transferShares _ _ _ out moved =>
    intro debt
    change out.policy c.underlying ≠ .absent
    rw [(Ledger.frame moved c.underlying c.distinct).1]
    exact valid.registered debt
  | _ => exact valid.registered

/-- Compose segments of vault history with different admission functions.
    Failed calls are included by the existing History.call constructor. -/
inductive Later (c : Config n) : State n m → State n m → Prop where
  | refl (s : State n m) : Later c s s
  | next {s t u : State n m} {auth : Ledger.Admit n} {e : Event n m}
      (prior : Later c s t) (step : Step c auth t e u) : Later c s u

theorem Later.history (prior : Later c s t) (calls : History c auth t u) : Later c s u := by
  have run := VaultExecution.refines calls
  clear calls
  induction run with
  | refl => exact prior
  | next _ step ih => exact ih.next step

theorem Later.call (prior : Later c s t) (grant : Ledger.Admit n) (actor : Fin n) (call : Call m) :
    Later c s (commit c grant t actor call) :=
  prior.history (.call (.start t) actor call)

theorem Valid.later (valid : Valid c s) (steps : Later c s t) : Valid c t := by
  induction steps with
  | refl => exact valid
  | next _ step ih => exact ih.step step

theorem reachable {l : Ledger.State n} {slot : Nat} (backed : Ledger.Backed l)
    (fresh : l.supply c.share = 0) (calls : History c auth (initial c l slot) s) :
    Valid c s :=
  (Valid.initial backed fresh slot).later ((Later.refl _).history calls)

theorem Later.saved (later : Later c s t) (found : s.request id = some r) :
    t.request id = some r ∧ (s.status id = .paid → t.status id = .paid) ∧ s.slot ≤ t.slot := by
  induction later with
  | refl => exact ⟨found, fun h => h, Nat.le_refl _⟩
  | next _ step ih =>
    obtain ⟨record, paid⟩ := immutable ih.1 (.next (.refl _) step)
    refine ⟨record, paid ∘ ih.2.1, Nat.le_trans ih.2.2 ?_⟩
    cases step <;> simp_all

def payment (c : Config n) (r : Request n) : Ledger.Op n :=
  ⟨c.underlying, .transfer c.custody r.owner r.amount⟩

/-- Even before maturity, the exact owner payment meets the precision,
    registration and funding conditions, including custody self-transfers. -/
theorem funded (valid : Valid c s) (found : s.request id = some r)
    (unpaid : s.status id ≠ .paid) :
    r.amount % quantum c = 0 ∧ s.assets + r.amount ≤ s.ledger.balance c.underlying c.custody ∧
    Ledger.allowed s.ledger c.underlying (payment c r).action = true := by
  obtain ⟨pos, aligned, _⟩ := valid.sound.terms id r found
  have pending := unpaid_funded valid.sound found unpaid
  have held := valid.sound.custody
  have present := valid.registered (by omega)
  exact ⟨aligned, by omega, by simp [Ledger.allowed, payment, present, pos]; omega⟩

theorem release (valid : Valid c s) (found : s.request id = some r)
    (unpaid : s.status id ≠ .paid) (due : r.due ≤ s.slot)
    (grant : auth s.ledger (payment c r) = true) :
    ∃ t, execute c auth s r.owner (.claim id) = some (.claim r.owner id r.amount, t) := by
  have legal := (funded valid found unpaid).2.2
  have admitted : ∃ out, Ledger.step auth s.ledger (payment c r) = some out := by
    change Ledger.allowed s.ledger (payment c r).asset (payment c r).action = true at legal
    simp [Ledger.step, grant, legal]
  obtain ⟨out, paid⟩ := admitted
  refine ⟨_, VaultExecution.complete (.claim _ _) (.claim s _ id r out found rfl ?_ paid)⟩
  cases tag : s.status id <;> simp_all

/-- A lifecycle tick is unnecessary. Waiting and ready claims both obey
    the saved deadline. The grant is checked on the actual current ledger. -/
theorem claim_iff (valid : Valid c s) :
    (∃ event t, execute c auth s a (.claim id) = some (event,t)) ↔
      ∃ r, s.request id = some r ∧ r.owner = a ∧ s.status id ≠ .paid ∧
        r.due ≤ s.slot ∧ auth s.ledger (payment c r) = true := by
  constructor
  · rintro ⟨event,t,ok⟩
    obtain ⟨record, claimed⟩ := VaultExecution.sound ok
    cases record
    cases claimed with
    | claim _ _ r _ found owner mature paid =>
      have due := mature.elim And.right (valid.sound.terms id r found).2.2
      refine ⟨r, found, owner, by grind, due, ?_⟩
      simpa only [payment, owner] using (Ledger.exact_step paid).1
  · rintro ⟨r,found,rfl,unpaid,due,grant⟩
    exact ⟨_, release valid found unpaid due grant⟩

/-- Advancing just the height suffices at the first eligible slot, without
    delivery of a tick. Height changes leave the grant's ledger input fixed. -/
theorem at_maturity (valid : Valid c s) (found : s.request id = some r)
    (unpaid : s.status id ≠ .paid) (before : s.slot ≤ r.due)
    (grant : auth s.ledger (payment c r) = true) :
    ∃ t, execute c auth { s with slot := r.due } r.owner (.claim id) =
      some (.claim r.owner id r.amount, t) :=
  release (valid.step (auth := auth) (.advance s r.due before))
    found unpaid (Nat.le_refl _) grant

/-- The burn fixes the beneficiary, amount and deadline. Changing delay or
    transferring other shares in the intervening history cannot alter them. -/
theorem original_iff {burnAuth : Ledger.Admit n} {owner : Fin n} (valid : Valid c s)
    (opened : execute c burnAuth s owner (.request id q) = some (e,t)) (later : Later c t u) :
    (∃ event v, execute c auth u a (.claim id) = some (event,v)) ↔
      owner = a ∧ u.status id ≠ .paid ∧ s.slot + s.delay ≤ u.slot ∧
        auth u.ledger ⟨c.underlying, .transfer c.custody owner q⟩ = true := by
  obtain ⟨record, burned⟩ := VaultExecution.sound opened
  cases record
  obtain ⟨_, _, _, found, _⟩ := request_exact valid.sound burned
  rw [claim_iff ((valid.step burned).later later)]
  simp [(later.saved found).1, payment]

/-- Refusal preserves the whole state. With a new grant, an immediate
    retry pays the recorded amount to the original owner. -/
theorem retry (valid : Valid c s) (found : s.request id = some r)
    (unpaid : s.status id ≠ .paid) (due : r.due ≤ s.slot)
    (denied : auth s.ledger (payment c r) = false) :
    execute c auth s r.owner (.claim id) = none ∧
    commit c auth s r.owner (.claim id) = s ∧
    ∀ (grant : Ledger.Admit n), grant s.ledger (payment c r) = true →
      ∃ t, execute c grant (commit c auth s r.owner (.claim id)) r.owner (.claim id) =
        some (.claim r.owner id r.amount,t) := by
  have fail : execute c auth s r.owner (.claim id) = none := by
    cases ok : execute c auth s r.owner (.claim id) with
    | none => rfl
    | some pair =>
      obtain ⟨event,t⟩ := pair
      obtain ⟨other, same, _, _, _, yes⟩ := (claim_iff valid).mp ⟨event,t,ok⟩
      cases Option.some.inj (found.symm.trans same)
      simp [denied] at yes
  have unchanged := (VaultExecution.rejected fail).1
  exact ⟨fail, unchanged, fun _ grant => by rw [unchanged]; exact release valid found unpaid due grant⟩

/-- A later retry also succeeds if still unpaid and granted at the new ledger. -/
theorem still_due (valid : Valid c s) (found : s.request id = some r)
    (due : r.due ≤ s.slot) (later : Later c s u) (unpaid : u.status id ≠ .paid)
    (grant : auth u.ledger (payment c r) = true) :
    ∃ t, execute c auth u r.owner (.claim id) = some (.claim r.owner id r.amount,t) := by
  obtain ⟨saved, _, monotone⟩ := later.saved found
  exact release (valid.later later) saved unpaid (Nat.le_trans due monotone) grant

/-- The recorded amount leaves the pending counter exactly once. A payment
    to custody itself retires the debt without changing any underlying balance. -/
theorem receipt (valid : Valid c s) (ok : execute c auth s a (.claim id) = some (e,t)) :
    ∃ amount due, s.request id = some ⟨a,amount,due⟩ ∧ due ≤ s.slot ∧
      e = .claim a id amount ∧ t.request id = some ⟨a,amount,due⟩ ∧
      t.status id = .paid ∧ t.pending + amount = s.pending ∧
      (a ≠ c.custody →
        t.ledger.balance c.underlying a = s.ledger.balance c.underlying a + amount ∧
        t.ledger.balance c.underlying c.custody + amount = s.ledger.balance c.underlying c.custody) ∧
      (a = c.custody → t.ledger.balance c.underlying = s.ledger.balance c.underlying) := by
  obtain ⟨record, claimed⟩ := VaultExecution.sound ok
  cases record
  obtain ⟨⟨due, mature, found⟩, _, _, paid, retired, _, _, _, moved, self⟩ :=
    claim_exact valid.sound claimed
  exact ⟨_, due, found, mature, rfl, (immutable found (.next (.refl _) claimed)).1,
    paid, retired, moved, self⟩

/-- Even a different host grant or caller cannot reopen a paid request. -/
theorem no_replay (valid : Valid c s) (ok : execute c auth s a (.claim id) = some (e,t))
    (later : Later c t u) (next : Ledger.Admit n) (caller : Fin n) :
    execute c next u caller (.claim id) = none := by
  obtain ⟨_, _, _, _, _, found, paid, _⟩ := receipt valid ok
  have final := (later.saved found).2.1 paid
  have current := (valid.step (VaultExecution.sound ok).2).later later
  cases again : execute c next u caller (.claim id) with
  | none => rfl
  | some pair =>
    obtain ⟨event,v⟩ := pair
    obtain ⟨_, _, _, unpaid, _⟩ := (claim_iff current).mp ⟨event,v,again⟩
    exact False.elim (unpaid final)

end SoraSwap.VaultRelease
