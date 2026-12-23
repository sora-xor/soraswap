/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmLedger

/-!
For reachable farms neither subtraction in a position's indexed reward
saturates. A positive emission transfers its entire scaled amount into
the positions and the aggregate floor gap, including after a resize.
-/
namespace SoraSwap.FarmAccrual
open Staking.Farm Cohorts FarmLedger

def Current (i : Index) (p : Position) : Prop :=
  p.debt ≤ i.value ∧ p.carryDebt ≤ p.stake * (i.value - p.debt) + share i p.stake

variable {i : Index} {n e : Nat} {p : Position} {ps : Book}

theorem growth (old : Current i p) (active : 0 < n) (positive : 0 < e) :
    let j := advance i n e
    Current j p ∧ value j p + share i p.stake =
      value i p + p.stake * (j.value - i.value) + share j p.stake := by
  let j := advance i n e
  have inc : i.value ≤ j.value := by simp [j,advance,Nat.ne_of_gt positive]
  obtain ⟨debt,carry⟩ := old
  have mul : p.stake * (j.value - p.debt) =
      p.stake * (i.value - p.debt) + p.stake * (j.value - i.value) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have floor := share_growth i p.stake n e active positive
  simp only [j,Current,value,pending] at *
  omega

theorem inactive (p : Position) (mem : p ∈ ps) (empty : total ps = 0) :
    p.stake = 0 := by
  induction ps with
  | nil => contradiction
  | cons x xs ih =>
    change x.stake + total xs = 0 at empty
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    exact ih tail (by omega)

/-- Clearing carry can affect only the position being checkpointed. -/
theorem untouched (l r : Book) (sum : n = total (l ++ p :: r)) :
    let j := (accrue i n p).1
    j = i ∨ total (l ++ r) = 0 := by
  simp only [accrue]
  split
  · rename_i h
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at sum ⊢
    right
    omega
  exact .inl rfl

theorem reachable {q : Nat} {s : Farm} {a : Totals} (h : History q s ps a) :
    ∀ x ∈ ps, Current s.index x := by
  induction h with
  | start => simp
  | register past ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [Current,fresh]
    exact ih _ tail
  | @advanceSlot s ps a past height rate topUp forward align ih =>
    intro x mem
    by_cases none : emission s height rate a.stake = 0
    · simpa only [sync,none,advance,ite_true] using ih x mem
    have active : 0 < a.stake := by
      apply Nat.pos_of_ne_zero
      intro empty
      simp [emission,empty] at none
    exact (growth (ih x mem) active (Nat.pos_of_ne_zero none)).1
  | @checkpoint s a l r p q past ih =>
    intro x mem
    have rest (mem : x ∈ l ++ r) : Current (accrue s.index a.stake p).1 x := by
      have old := ih x (by
        rcases List.mem_append.mp mem with left | right
        · exact List.mem_append_left _ left
        exact List.mem_append_right _ (List.mem_cons_of_mem _ right))
      rcases untouched (i := s.index) l r (valid past).stake with same | empty
      · rwa [same]
      have zero := inactive x mem empty
      simp [Current,zero,share,accrue] at old ⊢
      split <;> exact old
    simp only [List.mem_append,List.mem_cons] at mem
    rcases mem with left | rfl | right
    · exact rest (List.mem_append_left _ left)
    · simp [Current,updated,reset]
    · exact rest (List.mem_append_right _ right)
  | pay l r p tick unit precision past ih =>
    intro x mem
    simp only [List.mem_append,List.mem_cons] at mem
    rcases mem with left | rfl | right
    · exact ih _ (List.mem_append_left _ left)
    · exact ih p (List.mem_append_right _ List.mem_cons_self)
    · exact ih _ (List.mem_append_right _ (List.mem_cons_of_mem p right))

theorem positions (ok : ∀ x ∈ ps, Current i x) (active : 0 < n) (positive : 0 < e) :
    let j := advance i n e
    assets j ps + fractions i ps =
      assets i ps + total ps * (j.value - i.value) + fractions j ps := by
  induction ps with
  | nil => simp [assets,fractions,total]
  | cons x xs ih =>
    have first := (growth (ok x List.mem_cons_self) active positive).2
    have rest := ih fun y mem => ok y (List.mem_cons_of_mem _ mem)
    simp only [assets,fractions,total,List.map_cons,List.sum_cons,Nat.add_mul] at *
    omega

theorem reindex (ok : ∀ x ∈ ps, Current i x) (active : 0 < total ps) (positive : 0 < e) :
    liability (advance i (total ps) e) ps = liability i ps + e * scale := by
  let j := advance i (total ps) e
  obtain ⟨_,basis,balance⟩ := carry_bound i (total ps) e active positive
  have fresh : share j (total ps) = j.remainder := by
    unfold share
    rw [basis, Nat.mul_div_cancel _ active]
  have before := gap_exact i ps
  have after := gap_exact j ps
  have combined := positions ok active positive
  unfold liability
  dsimp only [j] at *
  omega

theorem synchronized {q : Nat} {s : Farm} {a : Totals} (past : History q s ps a)
    (height rate topUp : Nat) (forward : s.slot ≤ height) :
    required (sync s height rate a.stake topUp) ps = required s ps + topUp * scale := by
  rw [(valid past).stake]
  have eq := congrArg (· * scale) (budget s height rate (total ps) topUp forward).1
  simp only [Nat.add_mul] at eq
  have gain : liability (sync s height rate (total ps) topUp).index ps =
      liability s.index ps + emission s height rate (total ps) * scale := by
    by_cases none : emission s height rate (total ps) = 0
    · simp [sync,none,advance]
    have active : 0 < total ps := by
      apply Nat.pos_of_ne_zero
      intro empty
      simp [emission,empty] at none
    exact reindex (reachable past) active (Nat.pos_of_ne_zero none)
  unfold required
  omega

end SoraSwap.FarmAccrual
