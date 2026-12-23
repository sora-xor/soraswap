import SoraSwap.Ledger

/-! Gross and net effects of arbitrary admitted ledger traces. Unlike the
per-asset backing invariant, these statements hold even for an initially
inconsistent supply. They also cover accounts or asset IDs which alias. -/
namespace SoraSwap.Accounting
open Ledger

variable {n : Nat} {s t : State n} {auth : Admit n} {ops : List (Op n)}

def sumFor (a : Asset) (f : Action n → Nat) (xs : List (Op n)) : Nat :=
  (xs.map fun o => if o.asset = a then f o.action else 0).sum

theorem exact_batch (a : Asset) (i : Fin n) (h : run auth s ops = some t) :
    t.balance a i + sumFor a (debit i) ops = s.balance a i + sumFor a (credit i) ops ∧
    t.supply a + sumFor a destroyed ops = s.supply a + sumFor a issued ops := by
  induction ops generalizing s with
  | nil => simp [run] at h; simp [sumFor, h]
  | cons op rest ih =>
    cases e : step auth s op with
    | none => simp [run, e] at h
    | some u =>
      have tail := ih (s := u) (by simpa [run, e] using h)
      simp only [sumFor, List.map_cons, List.sum_cons] at tail ⊢
      by_cases eq : op.asset = a
      · subst a
        have delta := ((exact_step e).2.1 i).2
        have supply := (exact_step e).2.2
        simp only [ite_true]
        omega
      · obtain ⟨_, supply, bal⟩ := frame e a (Ne.symm eq)
        simpa [eq, supply, bal] using tail

/-- For every asset an account protected by the host's admission policy can
    lose at most the sum of its approved debits. No authority is inferred
    from a user name, request body or signature by this theorem. -/
theorem authorized_debits (a : Asset) (i : Fin n) (budget : Op n → Nat)
    (guard : ∀ u o, auth u o = true → o.asset = a → debit i o.action ≤ budget o)
    (h : run auth s ops = some t) :
    s.balance a i + sumFor a (credit i) ops ≤ t.balance a i + (ops.map budget).sum := by
  rw [← (exact_batch a i h).1]
  apply Nat.add_le_add_left
  induction ops generalizing s with
  | nil => simp [sumFor]
  | cons op rest ih =>
    cases e : step auth s op with
    | none => simp [run, e] at h
    | some u =>
      have tail := ih (s := u) (by simpa [run, e] using h)
      simp only [sumFor, List.map_cons, List.sum_cons] at tail ⊢
      apply Nat.add_le_add _ tail
      split
      · next eq => exact guard _ _ (exact_step e).1 eq
      · exact Nat.zero_le _

theorem protected_balance (a : Asset) (i : Fin n)
    (guard : ∀ u o, auth u o = true → o.asset = a → debit i o.action = 0) :
    s.balance a i ≤ (commit auth s ops).balance a i := by
  unfold commit
  cases h : run auth s ops with
  | none => simp
  | some t =>
    have b := authorized_debits a i (fun _ => 0)
      (fun u o g eq => Nat.le_of_eq (guard u o g eq)) h
    have zeros (xs : List (Op n)) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
      induction xs <;> simp_all
    rw [zeros] at b
    exact Nat.le_trans (Nat.le_add_right _ _) (by simpa using b)

end SoraSwap.Accounting
