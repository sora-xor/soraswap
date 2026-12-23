/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedAtom
import SoraSwap.QuotedSize

/-! Bound the UTF-8 bytes of a canonical JSON string leaf, including both
quotation marks. A valid name may use all 255 bytes for escaped characters. -/
namespace SoraSwap.ArgumentSize

open AssetValues (Value)
open IdSyntax (Profile)
open PayloadMetadata (quoted)
open QuotedSize (width)

set_option exponentiation.threshold 512

private def cost (xs : List Char) := width (xs.flatMap BodyCodec.escape)

private theorem sum (xs ys : List Char) : cost (xs ++ ys) = cost xs + cost ys := by
  rw [cost,List.flatMap_append,QuotedSize.append]
  rfl

private theorem digit {n : Nat} (small : n < 10) : cost [n.digitChar] = 1 := by
  have tab : ∀ i : Fin 10, cost [i.val.digitChar] = 1 := by decide +kernel
  exact tab ⟨n,small⟩

private theorem numeral (k : Nat) {n : Nat} (small : n < 10^(k+1)) :
    n.repr.toList.length ≤ k+1 ∧ cost n.repr.toList ≤ k+1 := by
  rw [Nat.toList_repr]
  induction k generalizing n with
  | zero =>
    have bound : n < 10 := small
    rw [Nat.toDigits_eq_ite (by decide),ite_eq_left bound,digit bound]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · rename_i bound
      rw [digit bound,List.length_singleton]
      omega
    · rw [Nat.pow_succ] at small
      have prior := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr small)
      rw [sum,digit (Nat.mod_lt _ (by decide)),List.length_append,List.length_singleton]
      omega

private theorem whole {n : Nat} (small : n ≤ 2^511) : cost n.repr.toList ≤ 154 :=
  (numeral 153 (Nat.lt_of_le_of_lt small (by decide))).2

private theorem integer {z : Int} (fit : AssetNumber.Fits z) :
    (quoted z.repr).length ≤ 512 := by
  unfold AssetNumber.Fits at fit
  rw [QuotedSize.wrapping,Int.repr_eq_ite]
  split
  · have h := whole (n := z.toNat) (by omega)
    change cost _ + 2 ≤ _
    omega
  · have h := whole (n := (-z).toNat) (by omega)
    rw [String.toList_append]
    change cost _ + 2 ≤ _
    rw [sum,show cost "-".toList = 1 from rfl]
    omega

private theorem zeros (n : Nat) : cost (List.replicate n '0') = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change cost (['0'] ++ _) = _
    rw [sum,ih,show cost ['0'] = 1 from rfl,Nat.add_comm]

private theorem trimmed (xs : List Char) :
    cost (xs.reverse.dropWhile (· == '0')).reverse ≤ cost xs := by
  obtain ⟨ys,h⟩ := List.dropWhile_suffix (l := xs.reverse) (· == '0')
  have eq := congrArg List.reverse h
  rw [List.reverse_append,List.reverse_reverse] at eq
  have h := congrArg cost eq
  rw [sum] at h
  omega

private theorem magnitude {n : Nat} (small : n ≤ 2^511 * 10^28) :
    cost (AssetNumber.magnitude n).toList ≤ 211 := by
  have a := whole (n := n / 10^28) ((Nat.div_le_iff_le_mul (by decide)).mpr (by omega))
  have b : cost (n % 10^28).repr.toList ≤ 28 := (numeral 27 (Nat.mod_lt n (by decide : 0 < 10^28))).2
  rw [AssetNumber.magnitude]
  split
  · omega
  · dsimp only
    simp only [String.toList_append,String.toList_ofList,sum,zeros]
    rw [show cost ".".toList = 1 from rfl]
    have c := trimmed (n % 10^28).repr.toList
    omega

private theorem decimal {s : String} {z : Int} (ok : AssetNumber.decimal s = some z) :
    (quoted s).length ≤ 512 := by
  obtain ⟨⟨m,d,_,fit,_,rfl⟩,rfl⟩ := AssetNumber.decimal_exact.mp ok
  have small : (m * 10 ^ (28 - d)).natAbs ≤ 2^511 * 10^28 := by
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul (by unfold AssetNumber.Fits at fit; omega)
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.sub_le _ d))
  have h := magnitude small
  rw [QuotedSize.wrapping,AssetNumber.render]
  change cost _ + 2 ≤ _
  split
  · omega
  · rw [String.toList_append,sum,show cost "-".toList = 1 from rfl]
    omega

private theorem account (d : UInt16) (bs : SigningFiles.Bytes) :
    (quoted (I105.Projection.render d bs)).length ≤ 512 := by
  have sent : (I105.Projection.sentinel d).length ≤ 6 := by
    rw [I105.Projection.sentinel]
    split
    · decide
    split
    · decide
    split
    · decide
    rw [List.length_cons]
    have h := (numeral 4 (n := d.toNat) (Nat.lt_trans d.toNat_lt (by decide))).1
    omega
  have h := QuotedSize.chars (I105.Projection.render d bs)
  rw [I105.Projection.render,String.toList_ofList,List.length_append,
    I105Symbols.symbols_length,List.length_append,I105Symbols.checksum_length] at h
  have w := I105.widths bs
  unfold I105.Projection.render
  omega

private theorem label {p : Profile} {s : String} (ok : IdSyntax.Label p s) :
    cost s.toList ≤ 126 := by
  have clean (c : Char) (mem : c ∈ s.toList) : 32 ≤ c.toNat := by
    have h := List.all_eq_true.mp ok.2.2.2.1 c mem
    simp only [IdSyntax.letter,decide_eq_true_eq,Char.le_def,UInt32.le_iff_toNat_le] at h
    rcases h with h | h | rfl | rfl
    · exact Nat.le_trans (by decide) h.1
    · exact Nat.le_trans (by decide) h.1
    · decide
    · decide
  have h := QuotedSize.printable s clean
  rw [QuotedSize.wrapping] at h
  have b := ok.2.1
  unfold cost
  omega

private theorem identifier {p : Profile} {x : Identifier.Id} (d : UInt16)
    (ok : Identifier.Valid p x) : (quoted (Identifier.text d x)).length ≤ 512 := by
  cases x with
  | account bs => exact account d bs
  | asset bs =>
    have h := QuotedSize.chars (AssetAddress.render bs)
    rw [AssetAddress.width] at h
    exact Nat.le_trans h (by decide)
  | name s =>
    have clean (c : Char) (mem : c ∈ s.toList) : 32 ≤ c.toNat := by
      have h := List.all_eq_true.mp ok.2.2.1 c mem
      simp only [IdSyntax.allowed,decide_eq_true_eq] at h
      exact Nat.le_of_lt h.1
    exact Nat.le_trans (QuotedSize.printable s clean) (by have h := ok.2.1; omega)
  | domain a b =>
    rw [Identifier.text,QuotedSize.wrapping,IdSyntax.literal,String.toList_ofList]
    change cost (a.toList ++ (['.'] ++ b.toList)) + 2 ≤ _
    rw [sum,sum,show cost ['.'] = 1 from rfl]
    have u := label ok.1
    have v := label ok.2
    omega

theorem bound {p : Profile} {d : UInt16} {v : Value}
    (ok : AssetValues.parse v.text v.kind = some v) (allowed : MixedAtom.Allowed p d v) :
    (quoted v.text).length ≤ 512 := by
  cases kind : MixedAtom.identifier v.kind with
  | some k =>
    obtain ⟨x,valid,_,eq⟩ := allowed k kind
    rw [← eq,(Identifier.types d x).2]
    exact identifier d valid
  | none =>
    cases v with
    | integer z =>
      obtain ⟨_,h,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact integer (AssetNumber.integer_exact.mp h).1
    | decimal z =>
      obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp ok
      exact decimal h
    | quantity q =>
      obtain ⟨_,h,_⟩ := Option.map_eq_some_iff.mp ok
      exact decimal (AssetNumber.quantity_decimal.mp h)
    | _ => contradiction

end SoraSwap.ArgumentSize
