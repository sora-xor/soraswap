/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAccess
import SoraSwap.Accounting

/-!
Principal operations of public calls. Assume the projected call plan
covers each invocation's emitted operation kinds, including any imports.
The list models atomic calls, omitting other changes such as network fees.
The admission function may vary with the call and the intermediate state.
-/
namespace SoraSwap.AssetTrace
open AssetAccess
variable {n : Nat}

def kind : Ledger.Action n → AssetAccess.Op
  | .registerOnce => .register
  | .mint .. => .mint
  | .burn .. => .burn
  | .transfer .. => .transfer

structure Invocation (n : Nat) where
  entry : Entry
  auth : Ledger.Admit n
  ops : List (Ledger.Op n)

def Mapped (entries : List Entry) (xs : List (Invocation n)) : Prop :=
  ∀ x ∈ xs, x.entry ∈ entries ∧ ∀ o ∈ x.ops, Reach x.entry.plan (kind o.action)

def execute (s : Ledger.State n) : List (Invocation n) → Ledger.State n
  | [] => s
  | x :: xs => execute (Ledger.commit x.auth s x.ops) xs

/-- A witness locates the actual invocation and instruction. The remainder
    of the same invocation must succeed too. A rolled-back prefix cannot
    serve as evidence. -/
def Event (s : Ledger.State n) (xs : List (Invocation n))
    (p : Entry → Ledger.Op n → Prop) : Prop :=
  ∃ before x after left o right u v final,
    xs = before ++ x :: after ∧ x.ops = left ++ o :: right ∧
    Ledger.run x.auth (execute s before) left = some u ∧ x.auth u o ∧
    Ledger.step x.auth u o = some v ∧ Ledger.run x.auth v right = some final ∧
    p x.entry o

def Attributed (entries : List Entry) (e : Entry) (o : Ledger.Op n) : Prop :=
  e ∈ entries ∧ e.mutable ∧ e.name ∈ origins entries (kind o.action) ∧
    admit e (kind o.action) ∧
    (kind o.action ≠ .transfer → e.role = .assetOps ∧ e.name ∈ issuers (kind o.action))

variable {entries : List Entry} {xs : List (Invocation n)} {s t : Ledger.State n}
  {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}

theorem backed (start : Ledger.Backed s) (xs : List (Invocation n)) :
    Ledger.Backed (execute s xs) := by
  induction xs generalizing s with
  | nil => exact start
  | cons x _ ih => exact ih (Ledger.batch_preserves x.auth x.ops start)

private theorem locate (R : Ledger.State n → Ledger.State n → Prop)
    (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (ok : Ledger.run auth s ops = some t) (changed : ¬ R s t) :
    ∃ left o right u v, ops = left ++ o :: right ∧ Ledger.run auth s left = some u ∧
      Ledger.step auth u o = some v ∧ Ledger.run auth v right = some t ∧ ¬ R u v := by
  induction ops generalizing s with
  | nil =>
    cases ok
    exact False.elim (changed (refl _))
  | cons o rest ih =>
    obtain ⟨v, moved, tail⟩ := Option.bind_eq_some_iff.mp ok
    by_cases first : R s v
    · obtain ⟨left, op, right, u, w, eq, pre, hit, post, bad⟩ :=
        ih tail (fun h => changed (trans _ _ _ first h))
      exact ⟨o :: left, op, right, u, w, by simp [eq], by simp [Ledger.run, moved, pre],
        hit, post, bad⟩
    · exact ⟨[], o, rest, s, v, rfl, rfl, moved, tail, first⟩

private theorem append_run {left right : List (Ledger.Op n)} {u : Ledger.State n}
    (first : Ledger.run auth s left = some u) (second : Ledger.run auth u right = some t) :
    Ledger.run auth s (left ++ right) = some t := by
  induction left generalizing s with
  | nil => cases first; exact second
  | cons o left ih =>
    obtain ⟨v, moved, tail⟩ := Option.bind_eq_some_iff.mp first
    simp [Ledger.run, moved, ih tail]

theorem Event.committed {x : Invocation n} {p : Entry → Ledger.Op n → Prop}
    (event : Event s [x] p) : ∃ out, Ledger.run x.auth s x.ops = some out := by
  obtain ⟨before, y, after, left, op, right, u, v, final, xs, eq, pre, _, hit, post, _⟩ := event
  cases before with
  | nil =>
    cases xs
    rw [eq]
    exact ⟨final, append_run (s := s) pre (by simp [Ledger.run, hit, post])⟩
  | cons => simp at xs

private theorem cause (pass : approved entries) (mapped : Mapped entries xs)
    (R : Ledger.State n → Ledger.State n → Prop)
    (refl : ∀ a, R a a) (trans : ∀ a b c, R a b → R b c → R a c)
    (p : Ledger.Op n → Prop)
    (inspect : ∀ a b o policy, Ledger.step policy a o = some b → ¬ R a b → p o)
    (changed : ¬ R s (execute s xs)) :
    Event s xs (fun e o => Attributed entries e o ∧ p o) := by
  induction xs generalizing s with
  | nil => exact False.elim (changed (refl _))
  | cons x xs ih =>
    by_cases first : R s (Ledger.commit x.auth s x.ops)
    · have rest : Mapped entries xs := fun y hy => mapped y (.tail _ hy)
      obtain ⟨before, y, after, left, o, right, u, v, final, eq, hit⟩ :=
        ih rest (fun h => changed (trans _ _ _ first h))
      exact ⟨x :: before, y, after, left, o, right, u, v, final, by simp [eq], hit⟩
    · unfold Ledger.commit at first
      cases batch : Ledger.run x.auth s x.ops with
      | none =>
        rw [batch] at first
        exact False.elim (first (refl _))
      | some out =>
        rw [batch] at first
        obtain ⟨left, o, right, u, v, eq, pre, hit, post, bad⟩ :=
          locate R refl trans batch first
        obtain ⟨member, covers⟩ := mapped x (.head _)
        have path := covers o (by simp [eq])
        have approvedOp : Attributed entries x.entry o :=
          ⟨member, mutating pass member path, (origins_iff _).mpr ⟨_, member, rfl, path⟩,
            approved_iff.mp pass _ member _ path, supply pass member path⟩
        exact ⟨[], x, xs, left, o, right, u, v, out, rfl, eq, pre,
          (Ledger.exact_step hit).1, hit, post, approvedOp, inspect _ _ _ _ hit bad⟩

theorem increase (pass : approved entries) (mapped : Mapped entries xs)
    (a : Ledger.Asset) (more : s.supply a < (execute s xs).supply a) :
    Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .mint) := by
  refine cause pass mapped (fun u v => v.supply a ≤ u.supply a)
    (fun _ => Nat.le_refl _) (fun _ _ _ x y => Nat.le_trans y x)
    (fun o => o.asset = a ∧ kind o.action = .mint) ?_ (Nat.not_le_of_lt more)
  intro u v o policy ok bad
  by_cases same : o.asset = a
  · refine ⟨same, ?_⟩
    subst a
    have eq := (Ledger.exact_step ok).2.2
    cases h : o.action <;> simp [h, Ledger.issued, Ledger.destroyed, kind] at eq ⊢ <;> omega
  · exact False.elim (bad (Nat.le_of_eq (Ledger.frame ok a (Ne.symm same)).2.1))

theorem decrease (pass : approved entries) (mapped : Mapped entries xs)
    (a : Ledger.Asset) (less : (execute s xs).supply a < s.supply a) :
    Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .burn) := by
  refine cause pass mapped (fun u v => u.supply a ≤ v.supply a)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (fun o => o.asset = a ∧ kind o.action = .burn) ?_ (Nat.not_le_of_lt less)
  intro u v o policy ok bad
  by_cases same : o.asset = a
  · refine ⟨same, ?_⟩
    subst a
    have eq := (Ledger.exact_step ok).2.2
    cases h : o.action <;> simp [h, Ledger.issued, Ledger.destroyed, kind] at eq ⊢ <;> omega
  · exact False.elim (bad (Nat.le_of_eq (Ledger.frame ok a (Ne.symm same)).2.1.symm))

theorem debit (pass : approved entries) (mapped : Mapped entries xs)
    (a : Ledger.Asset) (i : Fin n) (less : (execute s xs).balance a i < s.balance a i) :
    Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ 0 < Ledger.debit i o.action) := by
  refine cause pass mapped (fun u v => u.balance a i ≤ v.balance a i)
    (fun _ => Nat.le_refl _) (fun _ _ _ => Nat.le_trans)
    (fun o => o.asset = a ∧ 0 < Ledger.debit i o.action) ?_ (Nat.not_le_of_lt less)
  intro u v o policy ok bad
  by_cases same : o.asset = a
  · subst a
    have eq := ((Ledger.exact_step ok).2.1 i).2
    exact ⟨rfl, by omega⟩
  · have eq := (Ledger.frame ok a (Ne.symm same)).2.2
    exact False.elim (bad (Nat.le_of_eq (congrFun eq i).symm))

theorem credit (pass : approved entries) (mapped : Mapped entries xs)
    (a : Ledger.Asset) (i : Fin n) (more : s.balance a i < (execute s xs).balance a i) :
    Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ 0 < Ledger.credit i o.action) := by
  refine cause pass mapped (fun u v => v.balance a i ≤ u.balance a i)
    (fun _ => Nat.le_refl _) (fun _ _ _ x y => Nat.le_trans y x)
    (fun o => o.asset = a ∧ 0 < Ledger.credit i o.action) ?_ (Nat.not_le_of_lt more)
  intro u v o policy ok bad
  by_cases same : o.asset = a
  · subst a
    have eq := ((Ledger.exact_step ok).2.1 i).2
    exact ⟨rfl, by omega⟩
  · have eq := (Ledger.frame ok a (Ne.symm same)).2.2
    exact False.elim (bad (Nat.le_of_eq (congrFun eq i)))

theorem registration (pass : approved entries) (mapped : Mapped entries xs)
    (a : Ledger.Asset) (fresh : s.policy a = .absent)
    (now : (execute s xs).policy a ≠ .absent) :
    Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .register) := by
  refine cause pass mapped (fun u v => u.policy a = .absent → v.policy a = .absent)
    (fun _ h => h) (fun _ _ _ x y h => y (x h))
    (fun o => o.asset = a ∧ kind o.action = .register) ?_ (fun h => now (h fresh))
  intro u v o policy ok bad
  by_cases same : o.asset = a
  · subst a
    have absent : u.policy o.asset = .absent :=
      Classical.byContradiction fun h => bad (fun pre => False.elim (h pre))
    refine ⟨rfl, ?_⟩
    cases h : o.action <;> simp [Ledger.step, h, Ledger.allowed, absent, kind] at ok ⊢
  · exact False.elim (bad fun h => (Ledger.frame ok a (Ne.symm same)).1.trans h)

/-- All five changes are attributed using the same concrete bundle. -/
def Accountable (entries : List Entry) : Prop :=
  ∀ {n : Nat} (s : Ledger.State n) (xs : List (Invocation n)), Mapped entries xs →
    (Ledger.Backed s → Ledger.Backed (execute s xs)) ∧
    ∀ a, let t := execute s xs
    (s.supply a < t.supply a →
      Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .mint)) ∧
    (t.supply a < s.supply a →
      Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .burn)) ∧
    (s.policy a = .absent → t.policy a ≠ .absent →
      Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ kind o.action = .register)) ∧
    ∀ i, (t.balance a i < s.balance a i →
      Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ 0 < Ledger.debit i o.action)) ∧
    (s.balance a i < t.balance a i →
      Event s xs (fun e o => Attributed entries e o ∧ o.asset = a ∧ 0 < Ledger.credit i o.action))

theorem accountable (pass : approved entries) : Accountable entries := by
  intro n s xs mapped
  exact ⟨fun h => backed h xs, fun a =>
    ⟨increase pass mapped a, decrease pass mapped a, registration pass mapped a,
      fun i => ⟨debit pass mapped a i, credit pass mapped a i⟩⟩⟩

end SoraSwap.AssetTrace
