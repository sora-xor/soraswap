/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsScale

/-!
A static capacity check for options cash counters. The position counter
starts at one and a purchase requires an ID strictly below one billion.
Every successful purchase charges at most one settlement asset supply to
each counter. A close replaces the lock by at most its value in payments.
-/
namespace SoraSwap.OptionsLifetime

open OptionsCustody OptionsCustody.Projection
open LedgerScale (Safe tick limit checked)

variable {n m p old new : Nat} {sc : Ledger.Asset → Nat} {c : Config n}
  {s v : Factory n m p} {auth : Ledger.Admit n} {who : Fin n} {i : Call (n := n) m p}
  {j : Fin m} {k : Fin p} {q premium lock : Nat}

/-- The position ID guard and update on a successful call. -/
def Index (old new : Nat) : Call (n := n) m p → Prop
  | .buy .. => 0 < old ∧ old < 1_000_000_000 ∧ new = old + 1
  | _ => new = old

/-- Neither cumulative bound depends on the asset's scale. -/
structure Count (c : Config n) (s : Factory n m p) (next : Nat) : Prop where
  positive : 0 < next
  bound : next ≤ 1_000_000_000
  income : s.book.premiums ≤ s.ledger.supply c.asset * (next - 1)
  collateral : s.book.settled + s.book.reserved ≤ s.ledger.supply c.asset * (next - 1)

structure Ready (sc : Ledger.Asset → Nat) (c : Config n) (s : Factory n m p) (next : Nat) : Prop where
  scale : OptionsScale.Ready sc c s
  room : s.ledger.supply c.asset * 1_000_000_000 < limit sc c.asset
  count : Count c s next

theorem start {l : Ledger.State n} (safe : Safe sc l) (c : Config n) (m p : Nat)
    (room : l.supply c.asset * 1_000_000_000 < limit sc c.asset) :
    Ready sc c (empty l m p) 1 := by
  exact ⟨OptionsScale.start safe c m p,room,by constructor <;> simp [empty]⟩

/-- The premium comes from the buyer and the lock is covered before
    crediting that premium. Both are bounded by the opening supply. -/
theorem purchase (h : Sound c s)
    (ok : execute c auth s who (.buy j k q premium lock) = some v) :
    premium ≤ s.ledger.supply c.asset ∧ lock ≤ s.ledger.supply c.asset ∧
    v.book.premiums = s.book.premiums + premium ∧
    v.book.settled + v.book.reserved = s.book.settled + s.book.reserved + lock := by
  obtain ⟨leg,plan,paid,book⟩ := unpack ok
  rw [prepare] at plan
  split at plan
  · rename_i guards
    cases plan
    have debit := (transfer h.ledger paid).account
    have buyer := LedgerScale.balance_bound h.ledger c.asset who
    have factory := LedgerScale.balance_bound h.ledger c.asset c.factory
    have backing := h.backing
    have available := guards.2.2.2.2.2.1
    rw [book]
    simp only [ite_true,Nat.add_zero] at debit
    exact ⟨by omega,by omega,rfl,(Nat.add_assoc ..).symm⟩
  · contradiction

theorem counted (h : Sound c s) (count : Count c s old) (idx : Index old new i)
    (ok : execute c auth s who i = some v) : Count c v new := by
  have supply := (preserves h ok).2.1
  have keep (same : new = old) (income : v.book.premiums = s.book.premiums)
      (release : v.book.settled + v.book.reserved ≤ s.book.settled + s.book.reserved) :
      Count c v new := by
    subst new
    refine ⟨count.positive,count.bound,?_,?_⟩
    · rw [income,supply]
      exact count.income
    · rw [supply]
      exact Nat.le_trans release count.collateral
  cases i with
  | fund | withdraw | refund | surplus =>
    all_goals
      obtain ⟨leg,plan,_,book⟩ := unpack ok
      rw [prepare] at plan
      split at plan
      · cases plan
        exact keep idx (by rw [book]) (by rw [book]; exact Nat.le_refl _)
      · contradiction
  | close =>
    obtain ⟨leg,plan,_,book⟩ := unpack ok
    rw [prepare] at plan
    obtain ⟨pos,_,rest⟩ := Option.bind_eq_some_iff.mp plan
    dsimp only at rest
    split at rest
    · rename_i guards
      cases rest
      apply keep idx (by rw [book])
      rw [book]
      dsimp only
      have enough := guards.2.1
      omega
    · contradiction
  | buy =>
    obtain ⟨fee,deposit,income,collateral⟩ := purchase h ok
    obtain ⟨positive,bound,advance⟩ := idx
    have step : new - 1 = old - 1 + 1 := by omega
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [income,supply,step,Nat.mul_succ]
      exact Nat.add_le_add count.income fee
    · rw [collateral,supply,step,Nat.mul_succ]
      exact Nat.add_le_add count.collateral deposit

theorem budgets (h : Ready sc c s old) (idx : Index (n := n) old new (.buy j k q premium lock))
    (ok : execute c auth s who (.buy j k q premium lock) = some v) :
    s.book.premiums + premium < limit sc c.asset ∧
    s.book.settled + s.book.reserved + lock < limit sc c.asset := by
  have after := counted h.scale.sound h.count idx ok
  have capacity : v.ledger.supply c.asset * (new - 1) < limit sc c.asset := by
    rw [(preserves h.scale.sound ok).2.1]
    exact Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sub_le ..) after.bound)) h.room
  obtain ⟨_,_,income,collateral⟩ := purchase h.scale.sound ok
  rw [← income,← collateral]
  exact ⟨Nat.lt_of_le_of_lt after.income capacity,Nat.lt_of_le_of_lt after.collateral capacity⟩

/-- Alignment alone is sufficient once the purchase guard and payment
    have succeeded. No cumulative budget is supplied by a caller. -/
def Aligned (sc : Ledger.Asset → Nat) (c : Config n) : Call (n := n) m p → Prop
  | .fund _ q | .withdraw _ q | .close _ q | .surplus _ q => tick sc c.asset ∣ q
  | .refund .. => True
  | .buy _ _ q fee deposit =>
    tick sc c.asset ∣ q ∧ tick sc c.asset ∣ fee ∧ tick sc c.asset ∣ deposit

theorem inputs (h : Ready sc c s old) (idx : Index old new i) (aligned : Aligned sc c i)
    (ok : execute c auth s who i = some v) : OptionsScale.Inputs sc c s.book i := by
  cases i with
  | fund | withdraw | close | surplus | refund => exact aligned
  | buy => exact ⟨aligned.1,aligned.2.1,aligned.2.2,budgets h idx ok⟩

theorem accepted (h : Ready sc c s old) (idx : Index old new i) (aligned : Aligned sc c i)
    (ok : execute c auth s who i = some v) :
    Ready sc c v new ∧ OptionsScale.Inputs sc c s.book i ∧
    execute c (checked sc auth) s who i = some v := by
  have args := inputs h idx aligned ok
  obtain ⟨scale,same,_⟩ := OptionsScale.accepted h.scale args ok
  refine ⟨⟨scale,?_,counted h.scale.sound h.count idx ok⟩,args,same⟩
  rw [(preserves h.scale.sound ok).2.1]
  exact h.room

/-- Even an unaligned or out-of-range attempt cannot become a success
    by adding ledger checks. Rejection does not consume an ID. -/
theorem rejected (sc : Ledger.Asset → Nat) (deny : execute c auth s who i = none) :
    applyCall c auth s who i = s ∧ execute c (checked sc auth) s who i = none := by
  refine ⟨rollback deny,?_⟩
  cases result : execute c (checked sc auth) s who i with
  | none => rfl
  | some next =>
    obtain ⟨leg,plan,paid,_⟩ := unpack result
    have original : pay c auth s.ledger leg = some next.ledger := by
      simp only [pay,Ledger.step,checked,Bool.and_eq_true] at paid ⊢
      grind
    simp [execute,plan,original] at deny

/-- The opening supply and scale are fixed. Successful calls obey the
    position guard and alignment, while declined attempts are unrestricted. -/
inductive History (sc : Ledger.Asset → Nat) (c : Config n) (s : Factory n m p) (old : Nat) :
    Factory n m p → Nat → Prop where
  | start : History sc c s old s old
  | rejected {u : Factory n m p} {next : Nat} (prior : History sc c s old u next)
      (a : Ledger.Admit n) (actor : Fin n) (call : Call (n := n) m p)
      (deny : execute c a u actor call = none) :
      History sc c s old (applyCall c a u actor call) next
  | accepted {u v : Factory n m p} {next new : Nat} (prior : History sc c s old u next)
      (a : Ledger.Admit n) (actor : Fin n) (call : Call (n := n) m p)
      (idx : Index next new call) (aligned : Aligned sc c call)
      (ok : execute c a u actor call = some v) : History sc c s old v new

theorem preserved (h : Ready sc c s old) (calls : History sc c s old v new) :
    Ready sc c v new ∧ v.ledger.supply = s.ledger.supply ∧ old ≤ new := by
  induction calls with
  | start => exact ⟨h,rfl,Nat.le_refl _⟩
  | rejected _ _ _ _ deny ih => rwa [(rejected sc deny).1]
  | accepted _ _ _ call idx aligned ok ih =>
    refine ⟨(accepted ih.1 idx aligned ok).1,
      (preserves ih.1.scale.sound ok).2.1.trans ih.2.1,Nat.le_trans ih.2.2 ?_⟩
    cases call <;> simp only [Index] at idx <;> omega

variable {mgr : OptionsPosted.Manager n m p} {u : OptionsPosted.State n m p}
  {t : AssetIntent.Ticket} {act : OptionsPosted.Action n m p}

/-- The posted guard and write enforce the index discipline themselves. -/
theorem index (sel : OptionsPosted.Selected mgr u t who act i) (slot : Nat) (f : Factory n m p) :
    Index u.next (OptionsPosted.write u slot f act).next i := by
  cases sel with
  | fund | withdraw | surplus | close | sync | exercise => rfl
  | buy _ _ _ allowed =>
    simp only [OptionsPurchase.Projection.allowed,decide_eq_true_eq] at allowed
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,positive,bound,_⟩ := allowed
    exact ⟨positive,bound,rfl⟩

/-- Only the amounts supplied in a request need a scale assumption. -/
def Request (sc : Ledger.Asset → Nat) (mgr : OptionsPosted.Manager n m p) :
    OptionsPosted.Action n m p → Prop
  | .fund _ q | .withdraw _ q | .surplus _ q | .buy _ _ q => tick sc mgr.config.asset ∣ q
  | .exercise .. | .close .. | .sync .. => True

theorem request (h : Ready sc mgr.config u.cash u.next)
    (sel : OptionsPosted.Selected mgr u t who act i) (args : Request sc mgr act)
    (ok : execute mgr.config auth u.cash who i = some v) :
    OptionsScale.Request sc mgr u act := by
  have idx := index sel (mgr.now t) v
  cases sel with
  | buy => exact ⟨args,budgets h idx ok⟩
  | fund | withdraw | surplus | close | sync | exercise => exact args

theorem write (h : Ready sc mgr.config u.cash u.next)
    (sel : OptionsPosted.Selected mgr u t who act i)
    (scale : sc mgr.config.asset = mgr.scale.val) (args : Request sc mgr act)
    (ok : execute mgr.config auth u.cash who i = some v) (slot : Nat) :
    Ready sc mgr.config v (OptionsPosted.write u slot v act).next := by
  have full := OptionsScale.selection sel scale (request h sel args ok)
  have aligned : Aligned sc mgr.config i := by
    cases i with
    | buy => exact ⟨full.1,full.2.1,full.2.2.1⟩
    | fund | withdraw | surplus | close | refund => exact full
  exact (accepted h (index sel slot v) aligned ok).1

end SoraSwap.OptionsLifetime
