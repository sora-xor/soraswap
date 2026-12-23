/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
An elementary primality certificate. A full cycle of length n-1
exhausts all nonzero residues, so every such residue has an inverse.
Only the checks of small certificates use computation. No oracle for
primality, factorization or modular exponentiation is needed.
-/
namespace SoraSwap.PrimeOrder

def Prime (n : Nat) := 1 < n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n
def Fermat (n : Nat) := ∀ x, 0 < x → x < n → x ^ (n - 1) % n = 1

def pow (n x : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % n
  | fuel+1, k =>
    let y := pow n x fuel (k / 2)
    let z := y * y % n
    if k % 2 = 0 then z else z * x % n

theorem power (n x fuel k : Nat) (small : k < 2^fuel) : pow n x fuel k = x^k % n := by
  induction fuel generalizing k with
  | zero =>
    have : k = 0 := by simpa using small
    subst k; rfl
  | succ fuel ih =>
    rw [Nat.pow_succ] at small
    rw [pow,ih _ (by omega)]
    have h : x^(k/2) % n * (x^(k/2) % n) % n = x^(k/2+k/2) % n := by
      rw [Nat.pow_add,Nat.mod_mul_mod,Nat.mul_mod_mod]
    rw [h]
    split
    · exact congrArg (fun j => x^j % n) (by omega : k/2+k/2 = k)
    · rw [Nat.mod_mul_mod,← Nat.pow_succ]
      exact congrArg (fun j => x^j % n) (by omega : (k/2+k/2).succ = k)

variable {n g d k : Nat}

theorem prime (big : 1 < n) (all : Fermat n) : Prime n := by
  refine ⟨big,fun a dvd => ?_⟩
  have low : 0 < a := Nat.pos_of_dvd_of_pos dvd (by omega)
  have high := Nat.le_of_dvd (by omega : 0 < n) dvd
  by_cases eq : a = n
  · exact .inr eq
  have div : a ∣ a^(n-1) := by
    rw [show n-1 = n-2+1 by omega,Nat.pow_succ]
    exact Nat.dvd_mul_left _ _
  have one := (Nat.dvd_mod_iff dvd).mpr div
  rw [all a low (by omega)] at one
  exact .inl (Nat.eq_one_of_dvd_one one)

/-- A nontrivial divisor of a product has a listed prime factor. -/
theorem factor (fs : List Nat) (ps : ∀ q ∈ fs, Prime q)
    (div : d ∣ fs.prod) (big : 1 < d) : ∃ q ∈ fs, q ∣ d := by
  induction fs with
  | nil => have := Nat.eq_one_of_dvd_one div; omega
  | cons q fs ih =>
    by_cases hit : q ∣ d
    · exact ⟨q,by simp,hit⟩
    have cop : d.Coprime q := by
      apply Nat.gcd_eq_one_iff.mpr
      intro c cd cq
      rcases (ps q (by simp)).2 c cq with eq|rfl
      · exact eq
      · contradiction
    rw [List.prod_cons] at div
    obtain ⟨r,inside,rd⟩ := ih (fun x h => ps x (by simp [h])) (cop.dvd_of_dvd_mul_left div)
    exact ⟨r,by simp [inside],rd⟩

theorem multiple (one : g^d % n = 1) (times : d ∣ k) (big : 1 < n) :
    g^k % n = 1 := by
  obtain ⟨t,rfl⟩ := times
  rw [Nat.pow_mul,Nat.pow_mod,one,Nat.one_pow,Nat.mod_eq_of_lt big]

theorem least (positive : 0 < k) (one : g^k % n = 1) :
    ∃ r, 0 < r ∧ r ≤ k ∧ g^r % n = 1 ∧ ∀ j, 0 < j → g^j % n = 1 → r ≤ j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases smaller : ∃ j, 0 < j ∧ j < k ∧ g^j % n = 1
    · obtain ⟨j,pos,lt,hit⟩ := smaller
      obtain ⟨r,h,b,e,f⟩ := ih j lt pos hit
      exact ⟨r,h,by omega,e,f⟩
    · exact ⟨k,positive,Nat.le_refl _,one,fun j pos h =>
        Nat.le_of_not_lt (fun lt => smaller ⟨j,pos,lt,h⟩)⟩

def Cycle (n g : Nat) := g^(n-1) % n = 1 ∧ ∀ j, 0 < j → j < n-1 → g^j % n ≠ 1

theorem full (big : 1 < n) (fs : List Nat) (prod : fs.prod = n-1) (ps : ∀ q ∈ fs, Prime q)
    (one : g^(n-1) % n = 1) (short : ∀ q ∈ fs, g^((n-1)/q) % n ≠ 1) : Cycle n g := by
  refine ⟨one,?_⟩
  obtain ⟨r,pos,le,hit,minimal⟩ := least (by omega : 0 < n-1) one
  have div : r ∣ n-1 := by
    apply Nat.dvd_of_mod_eq_zero
    have m := multiple hit (Nat.dvd_mul_right r ((n-1)/r)) big
    have rem : g^((n-1)%r) % n = 1 := by
      calc
        _ = g^((n-1)%r) * (g^(r*((n-1)/r)) % n) % n := by rw [m,Nat.mul_one]
        _ = 1 := by rw [Nat.mul_mod_mod,← Nat.pow_add,Nat.mod_add_div,one]
    have := Nat.mod_lt (n-1) pos
    by_cases h : (n-1)%r = 0
    · exact h
    · have := minimal _ (by omega) rem; omega
  intro j lo hi eq
  have bound := minimal j lo eq
  obtain ⟨t,parts⟩ := div
  have many : 1 < t := by
    by_cases z : t = 0
    · subst t; simp at parts; omega
    by_cases u : t = 1
    · subst t; simp at parts; omega
    omega
  have tdvd : t ∣ fs.prod := by rw [prod,parts]; exact Nat.dvd_mul_left _ _
  obtain ⟨q,mem,qdiv⟩ := factor fs ps tdvd many
  apply short q mem
  apply multiple hit _ big
  rw [parts,Nat.dvd_div_iff_mul_dvd (Nat.dvd_trans qdiv (Nat.dvd_mul_left t r)),Nat.mul_comm q]
  exact Nat.mul_dvd_mul_left _ qdiv

theorem unique (ok : Cycle n g) {i j : Nat} (lt : i < j) (small : j < n-1)
    (same : g^i % n = g^j % n) : False := by
  apply ok.2 (j-i) (by omega) (by omega)
  have div := ok.1
  have e : g^(n-1-i) * g^i % n = 1 := by
    rw [← Nat.pow_add,Nat.sub_add_cancel (by omega),div]
  rw [Nat.mul_mod _ (g^i),same,← Nat.mul_mod,← Nat.pow_add] at e
  rw [show n-1-i+j = n-1+(j-i) by omega,Nat.pow_add,Nat.mul_mod,div,Nat.one_mul,Nat.mod_mod] at e
  exact e

theorem nonzero (ok : Cycle n g) (i : Nat) (small : i < n-1) : g^i % n ≠ 0 := by
  intro bad
  have eq : g^(n-1-i) * (g^i % n) % n = 1 := by
    rw [Nat.mul_mod_mod,← Nat.pow_add,Nat.sub_add_cancel (by omega),ok.1]
  rw [bad,Nat.mul_zero,Nat.zero_mod] at eq
  contradiction

theorem exhaustive (big : 1 < n) (ok : Cycle n g) (x : Nat) (pos : 0 < x) (lt : x < n) :
    ∃ i, i < n-1 ∧ g^i % n = x := by
  let powers := (List.range (n-1)).map (fun i => g^i % n)
  have fresh : powers.Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro i j hi hj ne same
    rcases Nat.lt_or_gt_of_ne ne with l|r
    · exact unique ok l (List.mem_range.mp hj) same
    · exact unique ok r (List.mem_range.mp hi) same.symm
  have nz : 0 ∉ powers := by
    intro h
    obtain ⟨i,mem,eq⟩ := List.mem_map.mp h
    exact nonzero ok i (List.mem_range.mp mem) eq
  have mem : x ∈ powers := by
    by_cases inside : x ∈ powers
    · exact inside
    have seen : (x :: 0 :: powers).Nodup :=
      List.nodup_cons.mpr ⟨by simp [inside,show x ≠ 0 by omega],List.nodup_cons.mpr ⟨nz,fresh⟩⟩
    have bound : x :: 0 :: powers ⊆ List.range n := by
      intro a hit
      apply List.mem_range.mpr
      simp only [List.mem_cons] at hit
      rcases hit with rfl|rfl|found
      · exact lt
      · omega
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp found
        exact Nat.mod_lt _ (by omega)
    have count := seen.length_le_of_subset bound
    simp only [List.length_cons,powers,List.length_map,List.length_range] at count
    omega
  simpa only [powers,List.mem_map,List.mem_range] using mem

theorem fermat (big : 1 < n) (ok : Cycle n g) : Fermat n := by
  intro x lo hi
  obtain ⟨i,_,rfl⟩ := exhaustive big ok x lo hi
  rw [← Nat.pow_mod,← Nat.pow_mul]
  exact multiple ok.1 (Nat.dvd_mul_left _ _) big

structure Step where
  modulus : Nat
  base : Nat
  factors : List Nat

def check (known : List Nat) (s : Step) :=
  let m := s.modulus - 1
  decide (1 < s.modulus ∧ m < 2^256 ∧ s.factors.prod = m) &&
  decide (pow s.modulus s.base 256 m = 1) &&
  s.factors.all (fun q => decide (q ∈ known) && decide (pow s.modulus s.base 256 (m/q) ≠ 1))

def Sound (known : List Nat) := ∀ q ∈ known, Prime q

theorem checked {known : List Nat} {s : Step} (prior : Sound known) (yes : check known s) :
    Prime s.modulus ∧ Fermat s.modulus := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at yes
  obtain ⟨⟨⟨big,small,prod⟩,one⟩,all⟩ := yes
  rw [power _ _ _ _ small] at one
  have ok := full big _ prod (fun q mem => prior q (all q mem).1) one (by
    intro q mem
    have h := (all q mem).2
    rw [power _ _ _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) small)] at h
    exact h)
  have f := fermat big ok
  exact ⟨prime big f,f⟩

def extend (known : List Nat) (s : Step) : List Nat :=
  if check known s then s.modulus :: known else known

theorem certified (xs : List Step) : ∀ known, Sound known → Sound (xs.foldl extend known) := by
  induction xs with
  | nil => exact fun _ ok => ok
  | cons s xs ih =>
    intro known prior
    apply ih
    rw [extend]
    split
    · rename_i yes
      intro q h
      rcases List.mem_cons.mp h with rfl|mem
      · exact (checked prior yes).1
      · exact prior q mem
    · exact prior

end SoraSwap.PrimeOrder
