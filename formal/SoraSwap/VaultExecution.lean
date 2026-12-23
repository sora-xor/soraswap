/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Vault

/-!
VaultManager, projected onto one registered vault. Use its actual underlying
scale and effective delay. A request ID is globally fresh exactly when its
projected lookup is empty. Assume consistent records for this vault, distinct
assets, authenticated calls, and representable arithmetic. The host handles
admission, including precision at mint and transfer. The burn has a separate
precision check for the future payment of the underlying.
-/
namespace SoraSwap.VaultExecution
open Vault

variable {n m : Nat}

inductive Call (m : Nat) where
  | deposit (amount : Nat)
  | request (id : Fin m) (amount : Nat)
  | claim (id : Fin m)

namespace Projection

def execute (c : Config n) (auth : Ledger.Admit n) (s : State n m) (a : Fin n) :
    Call m → Option (Event n m × State n m)
  | .deposit q => do
    guard (q > 0 ∧ a ≠ c.custody)
    let mid ← Ledger.step auth s.ledger ⟨c.underlying, .transfer a c.custody q⟩
    let out ← Ledger.step auth mid ⟨c.share, .mint a q⟩
    return (.deposit a q, { s with
      ledger := out, assets := s.assets + q, shares := s.shares + q })
  | .request id q => do
    guard (s.request id |>.isNone)
    guard (q > 0 ∧ s.shares ≥ q ∧ q / quantum c * quantum c = q)
    let out ← Ledger.step auth s.ledger ⟨c.share, .burn a q⟩
    return (.request a id q, { s with
      ledger := out, shares := s.shares - q, assets := s.assets - q,
      pending := s.pending + q,
      request := fun i => if i = id then some ⟨a,q,s.slot + s.delay⟩ else s.request i,
      status := fun i => if i = id then .waiting else s.status i })
  | .claim id => do
    let r ← s.request id
    guard (r.owner = a ∧ (s.status id = .waiting ∨ s.status id = .ready) ∧
      (s.status id = .waiting → s.slot ≥ r.due))
    let out ← Ledger.step auth s.ledger ⟨c.underlying, .transfer c.custody a r.amount⟩
    return (.claim a id r.amount, { s with
      ledger := out, pending := s.pending - r.amount,
      status := fun i => if i = id then .paid else s.status i })

end Projection
open Projection

variable {c : Config n} {auth : Ledger.Admit n} {s t u : State n m}
  {a : Fin n} {call : Call m} {event : Event n m} {id : Fin m} {q : Nat}

inductive Records (a : Fin n) : Call m → Event n m → Prop where
  | deposit (q : Nat) : Records a (.deposit q) (.deposit a q)
  | request (i : Fin m) (q : Nat) : Records a (.request i q) (.request a i q)
  | claim (i : Fin m) (q : Nat) : Records a (.claim i) (.claim a i q)

theorem precision : q / quantum c * quantum c = q ↔ q % quantum c = 0 := by
  constructor
  · intro h
    exact Nat.mod_eq_zero_of_dvd ⟨q / quantum c, by rw [Nat.mul_comm, h]⟩
  · intro h
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

theorem sound (ok : execute c auth s a call = some (event,t)) :
    Records a call event ∧ Step c auth s event t := by
  have fail : (failure : Option Unit) = none := rfl
  cases call with
  | deposit amount =>
    by_cases valid : amount > 0 ∧ a ≠ c.custody
    · simp [execute, guard, valid, Option.bind_eq_some_iff] at ok
      obtain ⟨mid, paid, out, mint, rfl, rfl⟩ := ok
      exact ⟨.deposit _, .deposit s a amount mid out valid.1 valid.2 paid mint⟩
    · simp [execute, guard, valid, fail] at ok
  | request i amount =>
    cases found : s.request i with
    | some r => simp [execute, guard, found, fail] at ok
    | none =>
      by_cases valid : amount > 0 ∧ s.shares ≥ amount ∧ amount / quantum c * quantum c = amount
      · simp [execute, guard, found, valid, Option.bind_eq_some_iff] at ok
        obtain ⟨out, burned, rfl, rfl⟩ := ok
        exact ⟨.request _ _, .request s a i amount out found valid.1 valid.2.1
          (precision.mp valid.2.2) burned⟩
      · simp [execute, guard, found, valid, fail] at ok
  | claim i =>
    cases found : s.request i with
    | none => simp [execute, found] at ok
    | some r =>
      by_cases valid : r.owner = a ∧ (s.status i = .waiting ∨ s.status i = .ready) ∧
          (s.status i = .waiting → s.slot ≥ r.due)
      · simp [execute, guard, found, valid, Option.bind_eq_some_iff] at ok
        obtain ⟨_, out, paid, rfl, rfl⟩ := ok
        refine ⟨.claim _ _, .claim s a i r out found valid.1 ?_ paid⟩
        exact valid.2.1.imp_left (fun waiting => ⟨waiting, valid.2.2 waiting⟩)
      · simp [execute, guard, found, valid, fail] at ok

theorem complete (record : Records a call event) (h : Step c auth s event t) :
    execute c auth s a call = some (event,t) := by
  cases record with
  | deposit q =>
    cases h with
    | deposit _ _ _ _ pos sep paid minted =>
      simp [execute, guard, pos, sep, paid, minted]
  | request i q =>
    cases h with
    | request _ _ _ _ fresh pos enough payable burned =>
      simp [execute, guard, fresh, pos, enough, precision.mpr payable, burned]
      exact ⟨rfl, rfl⟩
  | claim i q =>
    cases h with
    | claim _ _ r _ found owner mature paid =>
      rcases mature with ⟨waiting, due⟩ | ready
      · simp [execute, guard, found, owner, waiting, due, paid]
        rfl
      · simp [execute, guard, found, owner, ready, paid]
        rfl

/-- Agreement in both directions, including the exact request and ledger
    data. The amount on a claim event is loaded from the request. -/
theorem correspondence :
    execute c auth s a call = some (event,t) ↔ Records a call event ∧ Step c auth s event t :=
  ⟨sound, fun h => complete h.1 h.2⟩

def commit (c : Config n) (auth : Ledger.Admit n) (s : State n m)
    (a : Fin n) (call : Call m) : State n m :=
  ((execute c auth s a call).map Prod.snd).getD s

theorem committed (c : Config n) (auth : Ledger.Admit n) (s : State n m)
    (a : Fin n) (call : Call m) :
    Run c auth s (commit c auth s a call) := by
  unfold commit
  cases h : execute c auth s a call with
  | none => exact .refl s
  | some pair =>
    obtain ⟨e,t⟩ := pair
    exact .next (.refl s) (sound h).2

theorem rejected (failed : execute c auth s a call = none) :
    commit c auth s a call = s ∧ ∀ e v, Records a call e → ¬ Step c auth s e v := by
  refine ⟨by simp [commit, failed], ?_⟩
  intro e v record ok
  have success := complete record ok
  rw [failed] at success
  contradiction

/-- In particular, an admitted first leg cannot debit the customer if
    the second leg is refused. This includes denial of the mint policy. -/
theorem no_partial_deposit {mid : Ledger.State n}
    (paid : Ledger.step auth s.ledger ⟨c.underlying, .transfer a c.custody q⟩ = some mid)
    (denied : Ledger.step auth mid ⟨c.share, .mint a q⟩ = none) :
    execute c auth s a (.deposit q) = none ∧ commit c auth s a (.deposit q) = s := by
  have fail : (failure : Option Unit) = none := rfl
  have h : execute c auth s a (.deposit q) = none := by
    by_cases valid : q > 0 ∧ a ≠ c.custody
    · simp [execute, guard, valid, paid, denied]
    · simp [execute, guard, valid, fail]
  exact ⟨h,(rejected h).1⟩

theorem no_replay (first : execute c auth s a (.claim id) = some (event,t))
    (later : Run c auth t u) (caller : Fin n) :
    execute c auth u caller (.claim id) = none := by
  obtain ⟨record, claimed⟩ := sound first
  cases record
  cases second : execute c auth u caller (.claim id) with
  | none => rfl
  | some pair =>
    obtain ⟨next,v⟩ := pair
    obtain ⟨other, paid⟩ := sound second
    cases other
    exact False.elim (no_repeat_claim claimed later paid)

/-- A history can include failed attempts between successes. It preserves
    the accounting invariant even when users transfer shares between calls. -/
inductive History (c : Config n) (auth : Ledger.Admit n) : State n m → State n m → Prop where
  | start (s : State n m) : History c auth s s
  | call {s t : State n m} (prior : History c auth s t) (a : Fin n) (input : Call m) :
      History c auth s (commit c auth t a input)
  | other {s t u : State n m} {e : Event n m} (prior : History c auth s t)
      (step : Step c auth t e u) : History c auth s u

theorem refines (h : History c auth s t) : Run c auth s t := by
  induction h with
  | start => exact .refl _
  | other _ step ih => exact .next ih step
  | @call t _ caller input ih =>
    unfold commit
    cases result : execute c auth t caller input with
    | none => exact ih
    | some pair =>
      obtain ⟨e,v⟩ := pair
      exact .next ih (sound result).2

theorem accounting (safe : Sound c s) (h : History c auth s t) :
    Sound c t ∧ t.ledger.supply c.share = t.assets ∧
    t.assets + obligations t ≤ t.ledger.balance c.underlying c.custody := by
  have valid := run_sound safe (refines h)
  exact ⟨valid, valid.supply.trans valid.oneToOne.symm, valid.pending ▸ valid.custody⟩

end SoraSwap.VaultExecution
