/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdOrderPrime
import SoraSwap.EdBytes

/-!
The base has exact prime order. Its multiples at pruned scalar values
are distinct. This does not require that different seeds have different
digests or that distinct digests have different pruned values.
-/
namespace SoraSwap.EdOrder
open EdCurve (add neutral base)
open EdMultiple (times valid)

variable {m n r : Nat}

theorem cancel (h : add (times n) (times m) = times n) : times m = neutral := by
  have neg := EdLaw.negative (valid n)
  have zero : add (EdLaw.opp (times n)) (times n) = neutral :=
    (EdLaw.comm _ _).trans neg.2
  have back := EdLaw.assoc neg.1 (valid n) (valid m)
  rw [zero,h,zero,EdLaw.left (valid m)] at back
  exact back

theorem multiple (hz : times r = neutral) (i : Nat) : times (r*i) = neutral := by
  induction i with
  | zero => rw [Nat.mul_zero,times]
  | succ i ih =>
    rw [Nat.mul_succ,EdMultiple.split,ih,EdLaw.left (valid _),hz]

theorem least (pos : 0 < n) (hit : times n = neutral) :
    ∃ k, 0 < k ∧ times k = neutral ∧ ∀ j, 0 < j → times j = neutral → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ j, 0 < j ∧ j < n ∧ times j = neutral
    · obtain ⟨j,h,l,y⟩ := small
      exact ih j l h y
    · exact ⟨n,pos,hit,fun j p y => Nat.le_of_not_lt (fun lt => small ⟨j,p,lt,y⟩)⟩

theorem divides (pos : 0 < r) (hz : times r = neutral)
    (low : ∀ j, 0 < j → times j = neutral → r ≤ j) (hit : times n = neutral) : r ∣ n := by
  have eq : times (r*(n/r)+n%r) = neutral := by rw [Nat.div_add_mod,hit]
  rw [EdMultiple.split,multiple hz,EdLaw.left (valid _)] at eq
  apply Nat.dvd_of_mod_eq_zero
  by_cases h : n%r = 0
  · exact h
  · have := low _ (by omega) eq
    have := Nat.mod_lt n pos
    omega

theorem one : times 1 ≠ neutral := by decide +kernel

theorem exact_order : times n = neutral ↔ order ∣ n := by
  constructor
  · intro hit
    have big := prime.1
    obtain ⟨k,pos,hz,low⟩ := least (by omega : 0 < order) period
    rcases prime.2 k (divides pos hz low period) with eq|eq
    · rw [eq] at hz; exact (one hz).elim
    · rw [← eq]; exact divides pos hz low hit
  · rintro ⟨i,rfl⟩
    exact multiple period i

theorem interval (le : m ≤ n) : times m = times n ↔ order ∣ n-m := by
  have step := EdMultiple.split m (n-m)
  rw [Nat.add_sub_of_le le] at step
  rw [step,← exact_order]
  exact ⟨fun h => cancel h.symm,fun h => by rw [h,EdLaw.right (valid m)]⟩

def Pruned (n : Nat) := 2^254 ≤ n ∧ n < 2^255 ∧ 8 ∣ n

theorem distinct (a : Pruned m) (b : Pruned n) (le : m ≤ n) (same : times m = times n) :
    m = n := by
  have diff := (interval le).mp same
  have eight : 8 ∣ n-m := Nat.dvd_sub b.2.2 a.2.2
  have cop : Nat.Coprime 8 order := by decide +kernel
  have both := cop.mul_dvd_of_dvd_of_dvd eight diff
  by_cases h : m = n
  · exact h
  have limit : 2^255 < 8*order := by decide +kernel
  have high := b.2.1
  have := Nat.le_of_dvd (by omega : 0 < n-m) both
  omega

theorem injective (a : Pruned m) (b : Pruned n) :
    times m = times n ↔ m = n := by
  refine ⟨fun eq => ?_,congrArg times⟩
  rcases Nat.le_total m n with le|le
  · exact distinct a b le eq
  · exact (distinct b a le eq.symm).symm

theorem nontrivial (a : Pruned m) : times m ≠ neutral := by
  intro hit
  have cop : Nat.Coprime 8 order := by decide +kernel
  have both := cop.mul_dvd_of_dvd_of_dvd a.2.2 (exact_order.mp hit)
  have limit : 2^255 < 8*order := by decide +kernel
  have lo := a.1
  have hi := a.2.1
  have := Nat.le_of_dvd (by omega : 0 < m) both
  omega

end SoraSwap.EdOrder
