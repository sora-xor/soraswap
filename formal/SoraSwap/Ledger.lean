import Std

/-!
Principal amounts in units of 10⁻²⁸. An account index includes its balance
partition. The number of account indices is arbitrary. Asset definitions have
separate supplies. Host permissions, scale checks and other admission policy
are parameters, so the accounting proof does not depend on any grant.
-/
namespace SoraSwap.Ledger

abbrev Asset := Nat

inductive Policy where
  | absent | once | unlimited | closed
  deriving DecidableEq

inductive Action (n : Nat) where
  | registerOnce
  | transfer (src dst : Fin n) (amount : Nat)
  | mint (dst : Fin n) (amount : Nat)
  | burn (src : Fin n) (amount : Nat)

structure Op (n : Nat) where
  asset : Asset
  action : Action n

structure State (n : Nat) where
  policy : Asset → Policy
  supply : Asset → Nat
  balance : Asset → Fin n → Nat

variable {n : Nat}

def Backed (s : State n) : Prop :=
  ∀ a, ((List.finRange n).map (s.balance a)).sum = s.supply a

def debit (i : Fin n) : Action n → Nat
  | .transfer x _ q | .burn x q => if i = x then q else 0
  | _ => 0

def credit (i : Fin n) : Action n → Nat
  | .transfer _ y q | .mint y q => if i = y then q else 0
  | _ => 0

def issued : Action n → Nat
  | .mint _ q => q
  | _ => 0

def destroyed : Action n → Nat
  | .burn _ q => q
  | _ => 0

def nextPolicy (p : Policy) : Action n → Policy
  | .registerOnce => .once
  | .mint _ _ => if p = .once then .closed else p
  | _ => p

def allowed (s : State n) (a : Asset) : Action n → Bool
  | .registerOnce => decide (s.policy a = .absent ∧ s.supply a = 0)
  | .transfer x _ q => decide (s.policy a ≠ .absent ∧ 0 < q ∧ q ≤ s.balance a x)
  | .mint _ q => decide ((s.policy a = .once ∨ s.policy a = .unlimited) ∧ 0 < q)
  | .burn x q => decide (s.policy a ≠ .absent ∧ 0 < q ∧ q ≤ s.balance a x ∧ q ≤ s.supply a)

private def update (s : State n) (o : Op n) : State n where
  policy a := if a = o.asset then nextPolicy (s.policy a) o.action else s.policy a
  supply a := if a = o.asset then s.supply a - destroyed o.action + issued o.action else s.supply a
  balance a i := if a = o.asset then
      s.balance a i - debit i o.action + credit i o.action
    else s.balance a i

abbrev Admit (n : Nat) := State n → Op n → Bool

def step (auth : Admit n) (s : State n) (o : Op n) : Option (State n) :=
  if auth s o && allowed s o.asset o.action then some (update s o) else none

variable {auth : Admit n} {s t : State n} {o : Op n}

private theorem ok (h : step auth s o = some t) :
    auth s o = true ∧ allowed s o.asset o.action = true ∧ t = update s o := by
  simp [step] at h
  exact ⟨h.1.1, h.1.2, h.2.symm⟩

theorem frame (h : step auth s o = some t) (a : Asset) (ha : a ≠ o.asset) :
    t.policy a = s.policy a ∧ t.supply a = s.supply a ∧ t.balance a = s.balance a := by
  simp [(ok h).2.2, update, ha]

/-- The debit is actually funded, even when the destination aliases the source. -/
theorem exact_step (h : step auth s o = some t) :
    auth s o = true ∧
    (∀ i, debit i o.action ≤ s.balance o.asset i ∧
      t.balance o.asset i + debit i o.action = s.balance o.asset i + credit i o.action) ∧
    t.supply o.asset + destroyed o.action = s.supply o.asset + issued o.action := by
  obtain ⟨grant, enough, rfl⟩ := ok h
  refine ⟨grant, ?_, ?_⟩
  · intro i
    have le : debit i o.action ≤ s.balance o.asset i := by
      cases e : o.action <;> simp [e, allowed, debit] at enough ⊢
      all_goals split <;> simp_all
    simp only [update, ite_true]
    omega
  · have le : destroyed o.action ≤ s.supply o.asset := by
      cases e : o.action <;> simp [e, allowed, destroyed] at enough ⊢
      exact enough.2.2.2
    simp only [update, ite_true]
    omega

theorem self_transfer {a : Asset} {x : Fin n} {q : Nat}
    (h : step auth s ⟨a, .transfer x x q⟩ = some t) :
    t.balance a = s.balance a ∧ t.supply a = s.supply a := by
  refine ⟨funext fun i => ?_, ?_⟩
  · simpa [debit, credit] using ((exact_step h).2.1 i).2
  · simpa [issued, destroyed] using (exact_step h).2.2

private theorem sum_deltas (xs : List (Fin n)) (f g u v : Fin n → Nat)
    (eq : ∀ i, f i + u i = g i + v i) :
    (xs.map f).sum + (xs.map u).sum = (xs.map g).sum + (xs.map v).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := eq i
    omega

private theorem singleton_sum (xs : List (Fin n)) (x : Fin n) (q : Nat) (nd : xs.Nodup) :
    (xs.map fun i => if i = x then q else 0).sum = if x ∈ xs then q else 0 := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons, ih tail, List.mem_cons]
    by_cases h : i = x
    · subst i; simp [fresh]
    · simp [h, Ne.symm h]

-- Used under both the application and native handler toolchains.
private theorem unique_accounts (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.getElem_finRange]
  intro eq
  exact (Nat.ne_of_lt lt) (congrArg Fin.val eq)

private theorem net (action : Action n) :
    ((List.finRange n).map fun i => credit i action).sum + destroyed action =
    ((List.finRange n).map fun i => debit i action).sum + issued action := by
  have pulse (x : Fin n) (q : Nat) :
      ((List.finRange n).map fun i => if i = x then q else 0).sum = q := by
    simpa using singleton_sum (List.finRange n) x q (unique_accounts n)
  have zeros (xs : List (Fin n)) : (xs.map fun _ => (0 : Nat)).sum = 0 := by
    induction xs <;> simp_all
  cases action <;> simp [credit, debit, destroyed, issued, pulse, zeros]

theorem preserves (h : step auth s o = some t) (hs : Backed s) : Backed t := by
  intro a
  by_cases same : a = o.asset
  · subst a
    obtain ⟨_, bal, supply⟩ := exact_step h
    have sum := sum_deltas (List.finRange n) (t.balance o.asset) (s.balance o.asset)
      (fun i => debit i o.action) (fun i => credit i o.action) (fun i => (bal i).2)
    have := net o.action
    specialize hs o.asset
    omega
  · rw [(frame h a same).2.2, (frame h a same).2.1, hs]

def run (auth : Admit n) (s : State n) : List (Op n) → Option (State n)
  | [] => some s
  | op :: tail => (step auth s op).bind fun u => run auth u tail

def commit (auth : Admit n) (s : State n) (ops : List (Op n)) : State n :=
  (run auth s ops).getD s

/-- No prefix is committed if any instruction fails, including a nested call's effects. -/
theorem rollback {before after : List (Op n)}
    (pre : run auth s before = some t) (fail : step auth t o = none) :
    commit auth s (before ++ o :: after) = s := by
  suffices run auth s (before ++ o :: after) = none by simp [commit, this]
  induction before generalizing s with
  | nil => simp [run] at pre; subst s; simp [run, fail]
  | cons op tail ih =>
    cases h : step auth s op <;> simp [run, h] at pre ⊢
    exact ih pre

theorem batch_preserves (auth : Admit n) (ops : List (Op n)) (hs : Backed s) :
    Backed (commit auth s ops) := by
  suffices ∀ t, run auth s ops = some t → Backed t by
    unfold commit
    cases h : run auth s ops with
    | none => exact hs
    | some t => exact this t h
  induction ops generalizing s with
  | nil => simp [run, hs]
  | cons op tail ih =>
    intro t h
    cases e : step auth s op <;> simp [run, e] at h
    exact ih (preserves e hs) t h

theorem registered {a : Asset} (h : step auth s ⟨a, .registerOnce⟩ = some t) :
    t.policy a = .once := by
  simp [(ok h).2.2, update, nextPolicy]

theorem transfer_policy {a : Asset} {x y : Fin n} {qty : Nat}
    (h : step auth s ⟨a, .transfer x y qty⟩ = some t) : t.policy a = s.policy a := by
  simp [(ok h).2.2, update, nextPolicy]

theorem once_consumed {a : Asset} {dst : Fin n} {qty : Nat}
    (once : s.policy a = .once) (h : step auth s ⟨a, .mint dst qty⟩ = some t) :
    t.policy a = .closed := by
  simp [(ok h).2.2, update, nextPolicy, once]

/-- Neither re-registration nor burning the entire supply reopens issuance. -/
theorem closed_forever {a : Asset} (closed : s.policy a = .closed)
    (auth : Admit n) (ops : List (Op n)) :
    (commit auth s ops).policy a = .closed ∧ (commit auth s ops).supply a ≤ s.supply a := by
  suffices ∀ t, run auth s ops = some t → t.policy a = .closed ∧ t.supply a ≤ s.supply a by
    unfold commit
    cases h : run auth s ops with
    | none => exact ⟨closed, Nat.le_refl _⟩
    | some t => exact this t h
  induction ops generalizing s with
  | nil => simp [run, closed]
  | cons op tail ih =>
    intro t h
    cases e : step auth s op with
    | none => simp [run, e] at h
    | some u =>
      simp [run, e] at h
      have hu : u.policy a = .closed ∧ u.supply a ≤ s.supply a := by
        by_cases same : a = op.asset
        · obtain ⟨_, enough, rfl⟩ := ok e
          subst a
          cases eq : op.action <;>
            simp [update, eq, allowed, closed, nextPolicy, issued, destroyed] at enough ⊢
        · simpa [(frame e a same).1, (frame e a same).2.1] using
            And.intro closed (Nat.le_refl (s.supply a))
      obtain ⟨last, le⟩ := ih hu.1 t h
      exact ⟨last, Nat.le_trans le hu.2⟩

/-- Changing a single request changes the total by exactly its own delta. -/
theorem sum_change {m : Nat} (f g : Fin m → Nat) (id : Fin m)
    (other : ∀ j, j ≠ id → f j = g j) (xs : List (Fin m)) (nd : xs.Nodup) (mem : id ∈ xs) :
    (xs.map f).sum + g id = (xs.map g).sum + f id := by
  induction xs with
  | nil => simp at mem
  | cons j xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, List.sum_cons]
    by_cases h : j = id
    · subst j
      have eq : xs.map f = xs.map g := List.map_congr_left fun k hk =>
        other k fun heq => fresh (heq ▸ hk)
      rw [eq]
      omega
    · have := ih tail ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      rw [other j h]
      omega

end SoraSwap.Ledger
