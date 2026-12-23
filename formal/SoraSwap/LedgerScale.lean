/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Ledger

/-!
A uniform sufficient bound for principal quantities in the ledger model.
A scale is fixed per asset, including a newly registered definition.
Every input amount is a multiple of its settlement tick. The gross mint
budget does not rely on future burns, or on rejection of an earlier call.
These are hypotheses on traces, not restrictions added to the host.
-/
namespace SoraSwap.LedgerScale
open Ledger
set_option exponentiation.threshold 512

variable {n : Nat} {sc : Asset → Nat} {s t : State n} {o : Op n} {auth : Admit n}
  {ops left right : List (Op n)} {a : Asset} {x : Nat}

def tick (sc : Asset → Nat) (a : Asset) := 10 ^ (28 - sc a)
def limit (sc : Asset → Nat) (a : Asset) := 2 ^ 511 * tick sc a

def amount : Action n → Nat
  | .registerOnce => 0
  | .mint _ q | .burn _ q | .transfer _ _ q => q

def Aligned (sc : Asset → Nat) (o : Op n) := tick sc o.asset ∣ amount o.action

def gross (a : Asset) : List (Op n) → Nat
  | [] => 0
  | o :: rest => (if o.asset = a then issued o.action else 0) + gross a rest

def Budget (sc : Asset → Nat) (s : State n) (ops : List (Op n)) :=
  (∀ o ∈ ops, Aligned sc o) ∧ ∀ a, s.supply a + gross a ops < limit sc a

structure Safe (sc : Asset → Nat) (s : State n) : Prop where
  backed : Backed s
  digits : ∀ a, sc a ≤ 28
  supply : ∀ a, tick sc a ∣ s.supply a
  balance : ∀ a i, tick sc a ∣ s.balance a i
  capacity : ∀ a, s.supply a < limit sc a

/-- Storage at the asset scale itself is possible, before any reduction
    of trailing zeros. The equality uses scale-28 principal units. -/
def AtScale (scale x : Nat) :=
  scale ≤ 28 ∧ ∃ m : Nat, m < 2 ^ 511 ∧ m * 10 ^ 28 = x * 10 ^ scale

theorem atScale (digits : sc a ≤ 28) (aligned : tick sc a ∣ x) (capacity : x < limit sc a) :
    AtScale (sc a) x := by
  have pos : 0 < tick sc a := Nat.pow_pos (by decide)
  refine ⟨digits, x / tick sc a, (Nat.div_lt_iff_lt_mul pos).mpr capacity, ?_⟩
  have base : 10 ^ 28 = tick sc a * 10 ^ sc a := by
    rw [tick, ← Nat.pow_add, Nat.sub_add_cancel digits]
  rw [base, ← Nat.mul_assoc, Nat.div_mul_cancel aligned]

private theorem member_bound {xs : List Nat} (mem : x ∈ xs) : x ≤ xs.sum := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem mem
  rw [List.sum_append, List.sum_cons]
  omega

theorem balance_bound (backed : Backed s) (a : Asset) (i : Fin n) :
    s.balance a i ≤ s.supply a := by
  rw [← backed a]
  exact member_bound (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

theorem Safe.stored (safe : Safe sc s) (a : Asset) :
    AtScale (sc a) (s.supply a) ∧ ∀ i, AtScale (sc a) (s.balance a i) :=
  ⟨atScale (safe.digits a) (safe.supply a) (safe.capacity a),
   fun i => atScale (safe.digits a) (safe.balance a i)
     (Nat.lt_of_le_of_lt (balance_bound safe.backed a i) (safe.capacity a))⟩

theorem gross_append (a : Asset) (left right : List (Op n)) :
    gross a (left ++ right) = gross a left + gross a right := by
  induction left with
  | nil => simp [gross]
  | cons o rest ih => simp [gross, ih, Nat.add_assoc]

private theorem change (ok : step auth s o = some t) (a : Asset) :
    t.supply a ≤ s.supply a + (if o.asset = a then issued o.action else 0) := by
  by_cases same : a = o.asset
  · subst a
    simp only [ite_true]
    have h := (exact_step ok).2.2
    omega
  · rw [(Ledger.frame ok a same).2.1]
    exact Nat.le_add_right ..

private theorem deltas (aligned : Aligned sc o) :
    tick sc o.asset ∣ issued o.action ∧ tick sc o.asset ∣ destroyed o.action ∧
    ∀ i, tick sc o.asset ∣ debit i o.action ∧ tick sc o.asset ∣ credit i o.action := by
  unfold Aligned at aligned
  cases act : o.action <;> simp [act, amount, debit, credit, issued, destroyed] at aligned ⊢
  all_goals
    repeat' first | assumption | exact Nat.dvd_zero _ | apply And.intro | intro i | split

/-- The local bound checks a mint against current supply. It does not
    impose an additional supply requirement on a burn or transfer. -/
theorem preserve (safe : Safe sc s) (aligned : Aligned sc o)
    (room : s.supply o.asset + issued o.action < limit sc o.asset)
    (ok : step auth s o = some t) : Safe sc t := by
  obtain ⟨_, balance, supply⟩ := exact_step ok
  refine ⟨preserves ok safe.backed, safe.digits, ?_, ?_, ?_⟩
  · intro a
    by_cases eq : a = o.asset
    · subst a
      obtain ⟨issue, burn, _⟩ := deltas aligned
      rw [Nat.dvd_add_iff_left burn, supply]
      exact Nat.dvd_add (safe.supply _) issue
    · rw [(Ledger.frame ok a eq).2.1]
      exact safe.supply a
  · intro a i
    by_cases eq : a = o.asset
    · subst a
      obtain ⟨debitOK, creditOK⟩ := (deltas aligned).2.2 i
      rw [Nat.dvd_add_iff_left debitOK, (balance i).2]
      exact Nat.dvd_add (safe.balance _ _) creditOK
    · rw [(Ledger.frame ok a eq).2.2]
      exact safe.balance a i
  · intro a
    by_cases eq : a = o.asset
    · subst a
      omega
    · rw [(Ledger.frame ok a eq).2.1]
      exact safe.capacity a

theorem op_fits (safe : Safe sc s) (room : Budget sc s [o]) (ok : step auth s o = some t) :
    AtScale (sc o.asset) (amount o.action) := by
  have cap := room.2 o.asset
  simp only [gross, ite_true, Nat.add_zero] at cap
  apply atScale (safe.digits _) (room.1 _ (by simp))
  have funded := (exact_step ok).2.1
  cases act : o.action with
  | registerOnce | mint =>
    all_goals simp only [act, amount, issued] at cap ⊢; omega
  | transfer i | burn i =>
    all_goals
      have paid := (funded i).1
      have enough := balance_bound safe.backed o.asset i
      simp only [act, amount, issued, debit, ite_true] at paid cap ⊢
      omega

theorem batch (safe : Safe sc s) (room : Budget sc s ops) (ok : run auth s ops = some t) :
    Safe sc t ∧ ∀ a, t.supply a ≤ s.supply a + gross a ops := by
  induction ops generalizing s with
  | nil => cases ok; exact ⟨safe, fun _ => Nat.le_refl _⟩
  | cons first rest ih =>
    obtain ⟨u, move, tail⟩ := Option.bind_eq_some_iff.mp ok
    have capacity (a : Asset) : u.supply a + gross a rest < limit sc a := by
      apply Nat.lt_of_le_of_lt _ (room.2 a)
      rw [gross, ← Nat.add_assoc]
      exact Nat.add_le_add_right (change move a) _
    have cap := room.2 first.asset
    simp only [gross, ite_true] at cap
    have valid := preserve safe (room.1 first (by simp)) (by omega) move
    obtain ⟨next, bound⟩ := ih valid ⟨fun o h => room.1 o (.tail _ h), capacity⟩ tail
    refine ⟨next, fun a => Nat.le_trans (bound a) ?_⟩
    rw [gross, ← Nat.add_assoc]
    exact Nat.add_le_add_right (change move a) _

theorem prefix_safe (safe : Safe sc s) (room : Budget sc s (left ++ right))
    (ok : run auth s left = some t) : Safe sc t ∧ Budget sc t right := by
  have both (a : Asset) := room.2 a
  have ready : Budget sc s left := by
    refine ⟨fun o h => room.1 o (List.mem_append_left _ h), fun a => ?_⟩
    have h := both a
    rw [gross_append] at h
    omega
  obtain ⟨next, bound⟩ := batch safe ready ok
  refine ⟨next, fun o h => room.1 o (List.mem_append_right _ h), fun a => ?_⟩
  have cap := both a
  rw [gross_append, ← Nat.add_assoc] at cap
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_right (bound a) _) cap

theorem commit_safe (safe : Safe sc s) (room : Budget sc s ops) (auth : Admit n) :
    Safe sc (commit auth s ops) ∧ ∀ a, (commit auth s ops).supply a ≤ s.supply a + gross a ops := by
  unfold commit
  cases attempt : run auth s ops with
  | none => exact ⟨safe, fun _ => Nat.le_add_right ..⟩
  | some t => exact batch safe room attempt

/-- A value fitting at the full asset scale meets the tick and range
    criteria. A value stored at a reduced scale can exceed this bound. -/
theorem atScale_iff (digits : sc a ≤ 28) :
    AtScale (sc a) x ↔ tick sc a ∣ x ∧ x < limit sc a := by
  refine ⟨?_, fun h => atScale digits h.1 h.2⟩
  rintro ⟨_, m, bound, exactValue⟩
  have base : 10 ^ 28 = tick sc a * 10 ^ sc a := by
    rw [tick, ← Nat.pow_add, Nat.sub_add_cancel digits]
  rw [base, ← Nat.mul_assoc] at exactValue
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide)) exactValue
  rw [← eq]
  exact ⟨Nat.dvd_mul_left .., Nat.mul_lt_mul_of_pos_right bound (Nat.pow_pos (by decide))⟩

/-- Executable certificate for one step. This refines the mathematical
    ledger only, without changing any production admission rules. -/
def checked (sc : Asset → Nat) (auth : Admit n) : Admit n := fun s o =>
  auth s o && decide (amount o.action % tick sc o.asset = 0 ∧
    s.supply o.asset + issued o.action < limit sc o.asset)

theorem checked_step (safe : Safe sc s) :
    step (checked sc auth) s o = some t ↔
    step auth s o = some t ∧ AtScale (sc o.asset) (amount o.action) ∧ Safe sc t := by
  have separate : step (checked sc auth) s o = some t ↔
      step auth s o = some t ∧ Aligned sc o ∧
        s.supply o.asset + issued o.action < limit sc o.asset := by
    simp [step, checked, Aligned, Nat.dvd_iff_mod_eq_zero, and_assoc, and_left_comm, and_comm]
  rw [separate]
  constructor
  · rintro ⟨ok, aligned, room⟩
    refine ⟨ok, op_fits safe ?_ ok, preserve safe aligned room ok⟩
    refine ⟨by simpa using aligned, fun a => ?_⟩
    by_cases eq : o.asset = a
    · subst a; simpa [gross] using room
    · simpa [gross, eq] using safe.capacity a
  · rintro ⟨ok, amountOK, next⟩
    refine ⟨ok, ((atScale_iff (safe.digits _)).mp amountOK).1, ?_⟩
    have bound := next.capacity o.asset
    have previous := safe.capacity o.asset
    have change := (exact_step ok).2.2
    cases act : o.action <;> simp [act, issued, destroyed] at change ⊢ <;> omega

/-- Every successful transition in the batch has an encodable principal
    amount and leaves all assets backed and storable at their own scales. -/
def FitsTrace (sc : Asset → Nat) (auth : Admit n) (s : State n) (ops : List (Op n)) :=
  ∀ left o right u v, ops = left ++ o :: right →
    run auth s left = some u → step auth u o = some v →
      AtScale (sc o.asset) (amount o.action) ∧ Safe sc v

private theorem trace_cons (ok : step auth s o = some t) :
    FitsTrace sc auth s (o :: ops) ↔
      AtScale (sc o.asset) (amount o.action) ∧ Safe sc t ∧ FitsTrace sc auth t ops := by
  constructor
  · intro good
    have head := good [] o ops s t rfl rfl ok
    exact ⟨head.1, head.2, fun left op right u v split runLeft move =>
      good (o :: left) op right u v (by simp [split]) (by simp [run, ok, runLeft]) move⟩
  · rintro ⟨paid, next, rest⟩ left op right u v split runLeft move
    cases left with
    | nil =>
      cases split
      cases runLeft
      have := Option.some.inj (ok.symm.trans move)
      exact ⟨paid, this ▸ next⟩
    | cons first tail =>
      obtain ⟨rfl, eq⟩ := List.cons.inj split
      exact rest tail op right u v eq (by simpa [run, ok] using runLeft) move

/-- The dynamic check accepts exactly the original successful batches
    whose individual steps meet the full-scale criterion. In particular
    an earlier burn frees capacity before a later issuance. -/
theorem checked_run (safe : Safe sc s) :
    run (checked sc auth) s ops = some t ↔ run auth s ops = some t ∧ FitsTrace sc auth s ops := by
  induction ops generalizing s with
  | nil =>
    simp [run, FitsTrace]
  | cons first rest ih =>
    constructor
    · intro ok
      obtain ⟨u, head, tail⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨move, fits, valid⟩ := (checked_step safe).mp head
      obtain ⟨done, trace⟩ := (ih valid).mp tail
      exact ⟨Option.bind_eq_some_iff.mpr ⟨u, move, done⟩,
        (trace_cons move).mpr ⟨fits, valid, trace⟩⟩
    · rintro ⟨ok, safeTrace⟩
      obtain ⟨u, move, done⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨fits, valid, trace⟩ := (trace_cons move).mp safeTrace
      exact Option.bind_eq_some_iff.mpr ⟨u, (checked_step safe).mpr ⟨move, fits, valid⟩,
        (ih valid).mpr ⟨done, trace⟩⟩

theorem budget_trace (safe : Safe sc s) (room : Budget sc s ops) (auth : Admit n) :
    FitsTrace sc auth s ops := by
  rintro before op after u v rfl prior move
  obtain ⟨good, localRoom⟩ := prefix_safe safe room prior
  have single : Budget sc u [op] := by
    refine ⟨fun o member => localRoom.1 o (by simp [List.mem_singleton.mp member]), ?_⟩
    intro a
    have cap := localRoom.2 a
    simp only [gross] at cap ⊢
    omega
  have result := batch good single (auth := auth) (t := v) (by simp [run, move])
  exact ⟨op_fits good single move, result.1⟩

/-- The static budget preserves even a rejection and its rollback. -/
theorem same_run (safe : Safe sc s) (room : Budget sc s ops) (auth : Admit n) :
    run (checked sc auth) s ops = run auth s ops := by
  cases ordinary : run auth s ops with
  | some t => exact (checked_run safe).mpr ⟨ordinary, budget_trace safe room auth⟩
  | none =>
    cases result : run (checked sc auth) s ops with
    | none => rfl
    | some t => exact False.elim (by
        have := ((checked_run safe).mp result).1
        simp [ordinary] at this)

end SoraSwap.LedgerScale
