/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericScalar
import SoraSwap.AssetMagnitude

/-! A V1 scalar can be checked directly on its binary fields. At
positive scale the last mantissa digit must be nonzero. Show this
criterion equivalent to recovering the given scalar from the asset
formatter, including negative decimals and zero. -/
namespace SoraSwap.NumericCanonical
open NumericScalar (Scalar Valid value recover)
open AssetNumber (Fits parts render signed)

set_option exponentiation.threshold 512

def Canonical (x : Scalar) :=
  Fits x.m ∧ x.scale ≤ 28 ∧ (x.kind = .integer → x.scale = 0) ∧
  (x.kind = .quantity → 0 ≤ x.m) ∧ (x.scale = 0 ∨ x.m % 10 ≠ 0)

instance (x : Scalar) : Decidable (Canonical x) := by
  unfold Canonical
  infer_instance

private theorem negate {ds : List Char} {m : Nat}
    (pos : 0 < m) (ok : signed ds = some (m : Int)) :
    signed ('-' :: ds) = some (-(m : Int)) := by
  unfold signed at ok
  split at ok
  · cases read : AssetNumber.digits ds.tail <;> simp [read] at ok
    omega
  · obtain ⟨a,seen,h⟩ := Option.map_eq_some_iff.mp ok
    change (AssetNumber.digits ds).map (fun n => -(n : Int)) = _
    rw [seen]
    exact congrArg some (congrArg Neg.neg h)

private theorem negative {s : String} {m d : Nat}
    (pos : 0 < m) (ok : parts s = some ((m : Int),d)) :
    parts ("-" ++ s) = some (-(m : Int),d) := by
  unfold parts at ok ⊢
  rw [String.toList_append,show "-".toList = ['-'] from rfl,List.singleton_append,
      List.splitOn_cons_eq_ite_modifyHead,ite_eq_right (by decide : ¬ ('-' == '.') = true)]
  split at ok
  · rename_i a eq
    obtain ⟨_,seen,h⟩ := Option.map_eq_some_iff.mp ok
    cases h
    rw [eq]
    exact Option.map_eq_some_iff.mpr ⟨_,negate pos seen,rfl⟩
  · rename_i a b eq
    obtain ⟨_,seen,h⟩ := Option.map_eq_some_iff.mp ok
    cases h
    rw [eq]
    exact Option.map_eq_some_iff.mpr ⟨_,negate pos seen,rfl⟩
  · contradiction

theorem normalized (z : Int) :
    ∃ m : Int, ∃ d : Nat, parts (render z) = some (m,d) ∧ d ≤ 28 ∧
      z = m * 10^(28-d) ∧ (d = 0 ∨ m % 10 ≠ 0) := by
  obtain ⟨m,d,read,scale,eq,trim⟩ := AssetMagnitude.normalized z.natAbs
  have units := congrArg Int.ofNat eq
  change (z.natAbs : Int) = (m : Int) * 10^(28-d) at units
  rw [render]
  split
  · exact ⟨m,d,read,scale,by omega,by omega⟩
  · have pos : 0 < m := by
      apply Nat.pos_of_ne_zero
      intro no
      rw [no,Nat.zero_mul] at eq
      omega
    exact ⟨-(m : Int),d,negative pos read,scale,by rw [Int.neg_mul]; omega,by omega⟩

private theorem scale_le {m a : Int} {d b : Nat} (size : d ≤ 28) (other : b ≤ 28)
    (trim : d = 0 ∨ m % 10 ≠ 0) (eq : m * 10^(28-d) = a * 10^(28-b)) : d ≤ b := by
  have abs := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow] at abs
  change m.natAbs * 10^(28-d) = a.natAbs * 10^(28-b) at abs
  have unscaled : a.natAbs * 10^28 = m.natAbs * 10^(28-d) * 10^b := by
    rw [abs,Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel other]
  exact (AssetMagnitude.minimal size rfl (by omega) unscaled).1

theorem rendered {m : Int} {d : Nat} (size : d ≤ 28) :
    parts (render (m * 10^(28-d))) = some (m,d) ↔ d = 0 ∨ m % 10 ≠ 0 := by
  obtain ⟨a,b,read,other,eq,reduced⟩ := normalized (m * 10^(28-d))
  rw [read]
  constructor
  · intro h
    cases h
    exact reduced
  · intro trim
    have same := Nat.le_antisymm (scale_le size other trim eq) (scale_le other size reduced eq.symm)
    subst b
    have pos : (0 : Int) < 10^(28-d) := Int.pow_pos (by decide)
    have eq' : m = a := Int.eq_of_mul_eq_mul_right (by omega) eq
    rw [eq']

theorem exact {x : Scalar} : Canonical x ↔ Valid x := by
  unfold Canonical Valid
  apply and_congr_right
  intro fits
  apply and_congr_right
  intro scale
  apply and_congr_right
  intro whole
  apply and_congr_right
  intro nonneg
  rcases x with ⟨k,m,d⟩
  cases k with
  | integer =>
    have zero : d = 0 := whole rfl
    subst d
    change (0 = 0 ∨ m % 10 ≠ 0) ↔ (AssetNumber.integer m.repr).map _ = _
    rw [AssetNumber.integer_exact.mpr ⟨fits,rfl⟩]
    exact iff_of_true (.inl rfl) rfl
  | decimal =>
    rw [← rendered scale]
    simp [recover,value,AssetValues.Value.text,NumericScalar.units]
  | quantity =>
    rw [← rendered scale]
    have pos : 0 ≤ m * 10^(28-d) :=
      Int.mul_nonneg (nonneg rfl) (Int.pow_nonneg (by decide : (0:Int) ≤ 10))
    have magnitude : (m * 10^(28-d)).toNat = (m * 10^(28-d)).natAbs := by omega
    simp [recover,value,AssetValues.Value.text,NumericScalar.units,render,pos,magnitude]

end SoraSwap.NumericCanonical
