/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.I105Groups
import SoraSwap.I105Payload
import SoraSwap.Authority

/-!
Convert the 50-byte account representation into the symbols consumed by
the native I105 writer. Only the first emitted block loses leading zero
digits. Leading zero input bytes are counted separately.
-/
namespace SoraSwap.I105Horner

open SigningFiles (Bytes)
open I105Radix I105Groups I105Groups.Projection I105.Projection

namespace Projection

def block (g : Nat) := digits 105 4 g

def emit (groups : List Nat) : List Nat :=
  match groups.reverse with
  | [] => []
  | g :: rest => (block g).dropWhile (· == 0) ++ rest.flatMap block

def zeros (bs : Bytes) := (bs.takeWhile (· == 0)).length

def base105 (bs : Bytes) :=
  List.replicate (zeros bs) 0 ++ emit (consume [] (words bs))

def nativeText (chain : UInt16) (bs : Bytes) :=
  String.ofList (sentinel chain ++ I105Symbols.symbols (base105 bs ++ I105Symbols.checksum bs))

end Projection

open Projection

variable {gs ds : List Nat} {x g n : Nat} {bs : Bytes}

theorem block_eq (small : g < radix) :
    block g = [g / 105 / 105 / 105 % 105,g / 105 / 105 % 105,g / 105 % 105,g % 105] ∧
    g / 105 / 105 / 105 / 105 = 0 ∧ ∀ d ∈ block g, d < 256 := by
  refine ⟨rfl,?_,fun d h => Nat.lt_trans (digits_lt (by decide : 0 < 105) 4 g d h) (by decide)⟩
  unfold radix at small
  omega

theorem padded (small : ∀ a ∈ gs, a < radix) :
    (gs.flatMap block).length = 4 * gs.length ∧
    value 105 (gs.flatMap block) = value radix gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a gs ih =>
    obtain ⟨len,eq⟩ := ih (fun b h => small b (.tail _ h))
    have first : value 105 (block a) = a :=
      value_digits (by decide) (small a (.head _))
    rw [List.flatMap_cons,List.length_append,show (block a).length = 4 from length_digits ..,
      value_append,first,len,eq,value,Nat.pow_mul,List.length_cons]
    exact ⟨by omega,rfl⟩

theorem top (rep : Represents gs x) : gs.reverse.head? ≠ some 0 := by
  rcases h : gs.reverse with _ | ⟨d,rest⟩
  · simp
  have small : ∀ a ∈ d :: rest, a < radix := by
    rw [← h]; simpa using rep.small
  have len := congrArg List.length h
  rw [List.length_reverse,List.length_cons] at len
  have low : radix ^ rest.length ≤ x := Nat.le_of_not_gt fun lt => by
    have := rep.minimal rest.length lt
    omega
  have eq := rep.exactValue
  rw [magnitude,h] at eq
  exact I105Payload.no_zero small (by rw [eq,List.length_cons,Nat.add_sub_cancel]; exact low)

theorem trim (ds : List Nat) :
    value 105 (ds.dropWhile (· == 0)) = value 105 ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.dropWhile_cons]
    split
    · rename_i h
      rw [beq_iff_eq] at h
      rw [ih,value,h]; simp
    · rfl

theorem significant (rep : Represents gs x) :
    value 105 (emit gs) = x ∧ (∀ d ∈ emit gs, d < 105) ∧ (emit gs).head? ≠ some 0 := by
  have small : ∀ a ∈ gs.reverse, a < radix := by simpa using rep.small
  have count := (padded small).2.trans rep.exactValue
  have first := top rep
  have digitsOk (a : Nat) : ∀ d ∈ block a, d < 105 := digits_lt (by decide) _ _
  unfold emit
  cases h : gs.reverse with
  | nil =>
    rw [h] at count
    exact ⟨count,by simp,by simp⟩
  | cons a rest =>
    rw [h] at count small first
    rw [List.flatMap_cons,value_append] at count
    have ne : (block a).dropWhile (· == 0) ≠ [] := by
      intro nil
      have eq : value 105 (block a) = a :=
        value_digits (by decide) (small a (.head _))
      rw [← trim,nil] at eq
      exact first (congrArg some eq.symm)
    refine ⟨?_,?_,?_⟩
    · rw [value_append,trim,count]
    · intro d mem
      rcases List.mem_append.mp mem with left | right
      · exact digitsOk a _ ((List.dropWhile_suffix _).mem left)
      · obtain ⟨b,_,atB⟩ := List.mem_flatMap.mp right
        exact digitsOk b _ atB
    · intro bad
      have nope := List.head?_dropWhile_not (· == 0) (block a)
      rw [List.head?_append] at bad
      cases hd : ((block a).dropWhile (· == 0)).head? with
      | none => exact ne (List.head?_eq_none_iff.mp hd)
      | some d =>
        rw [hd] at bad
        have bad' : some d = some (0 : Nat) := bad
        rw [hd,bad'] at nope
        contradiction

theorem shortest (first : ds.head? ≠ some 0) (fit : value 105 ds < 105^n) :
    ds.length ≤ n := by
  cases ds with
  | nil => simp
  | cons d ds =>
    have nonzero : d ≠ 0 := fun h => first (congrArg some h)
    rw [value] at fit
    have step : 105 ^ ds.length ≤ d * 105 ^ ds.length := Nat.le_mul_of_pos_left _ (by omega)
    apply Classical.byContradiction
    intro tooLong
    have le := Nat.pow_le_pow_right (by decide : 0 < 105) (show n ≤ ds.length by
      rw [List.length_cons] at tooLong
      omega)
    omega

theorem projection (size : bs.length = 50) :
    Represents (consume [] (words bs)) (number bs) := by
  obtain ⟨_,small,eq⟩ := input size
  exact eq ▸ represented small

theorem space (size : bs.length = 50) :
    (base105 bs).length ≤ 60 ∧ ∀ d ∈ base105 bs, d < 105 := by
  let rest := bs.dropWhile (· == 0)
  have len : zeros bs + rest.length = 50 := by
    rw [zeros,← List.length_append,List.takeWhile_append_dropWhile,size]
  have fit := number_lt rest
  rw [show number rest = number bs from I105Payload.trim_number bs] at fit
  have bound : 256^rest.length ≤ 105^(60 - zeros bs) := by
    have all : ∀ i : Fin 51, 256^i.val ≤ 105^(10+i.val) := by decide +kernel
    rw [show 60 - zeros bs = 10 + rest.length by omega]
    exact all ⟨rest.length,by omega⟩
  obtain ⟨eq,small,head⟩ := significant (projection size)
  have result := shortest head (eq ▸ Nat.lt_of_lt_of_le fit bound :
    value 105 (emit (consume [] (words bs))) < 105 ^ (60 - zeros bs))
  rw [base105,List.length_append,List.length_replicate]
  refine ⟨by omega,?_⟩
  intro d mem
  rcases List.mem_append.mp mem with zero | hit
  · have same := (List.mem_replicate.mp zero).2
    omega
  · exact small d hit

private theorem byte_width {xs ys : Bytes} (first : xs.head? ≠ some 0)
    (eq : number xs = number ys) : xs.length ≤ ys.length := by
  cases xs with
  | nil => simp
  | cons d xs =>
    have ne : d.toNat ≠ 0 := fun h => first (congrArg some (UInt8.toNat_inj.mp h))
    have bound := number_lt ys
    rw [← eq,number_cons] at bound
    have step : 256 ^ xs.length ≤ d.toNat * 256 ^ xs.length := Nat.le_mul_of_pos_left _ (by omega)
    apply Classical.byContradiction
    intro large
    rw [List.length_cons] at large
    have le := Nat.pow_le_pow_right (by decide : 0 < 256) (show ys.length ≤ xs.length by omega)
    omega

private theorem byte_unique {xs ys : Bytes} (x : xs.head? ≠ some 0) (y : ys.head? ≠ some 0)
    (eq : number xs = number ys) : xs = ys := by
  have length := Nat.le_antisymm (byte_width x eq) (byte_width y eq.symm)
  have unpack (l : Bytes) :
      (digits 256 l.length (number l)).map Nat.toUInt8 = l := by
    have good : ∀ d ∈ l.map UInt8.toNat, d < 256 := by
      intro d h
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
      exact b.toNat_lt
    have digits := digits_value (by decide) good
    rw [List.length_map] at digits
    simp [number,digits,List.map_map,Function.comp_def]
  have left := unpack xs
  rw [length,eq,unpack] at left
  exact left.symm

theorem leading (n : Nat) (ds : List Nat) :
    I105Payload.Projection.decode (List.replicate n 0 ++ ds) =
      List.replicate n 0 ++ I105Payload.Projection.decode ds := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,I105Payload.expands,ih,
      List.replicate_succ,List.cons_append]

theorem restore (bs : Bytes) :
    List.replicate (zeros bs) 0 ++ bs.dropWhile (· == 0) = bs := by
  induction bs with
  | nil => rfl
  | cons d ds ih =>
    by_cases h : d = 0
    · subst d
      simp [zeros,List.replicate_succ] at ih ⊢
      exact ih
    · simp [zeros,h]

/-- All fifty-byte strings, including the all-zero value, round-trip.
    This theorem is about conversion alone. The native address parser
    also checks account class and checksum. -/
theorem round_trip (size : bs.length = 50) : I105Payload.Projection.decode (base105 bs) = bs := by
  obtain ⟨eq,small,head⟩ := significant (projection size)
  have canonical : (I105Payload.Projection.decode (emit (consume [] (words bs)))).head? ≠ some 0 := by
    rw [I105Payload.significant head]
    exact I105Payload.trim_zero _
  have same := byte_unique canonical (I105Payload.trim_zero bs)
    ((I105Payload.decode_number small).trans (eq.trans (I105Payload.trim_number bs).symm))
  rw [base105,leading,same,restore]

theorem exact_body (ok : valid bs = true) : base105 bs = body bs := by
  have noZeros : zeros bs = 0 := by
    match bs with
    | [] | [_] => contradiction
    | a :: b :: tail =>
      rw [valid,decide_eq_true_eq] at ok
      have ne : a ≠ 0 := by
        rcases ok.2 with ⟨rfl,_⟩ | ⟨rfl | rfl,_⟩ <;> decide
      simp [zeros,ne]
  obtain ⟨eq,small,head⟩ := significant (projection (I105.bounds ok).1)
  have limits := I105.range ok
  rw [← eq] at limits
  have length := I105Payload.same_size (by decide : 0 < 105) head small limits.1 limits.2
  have result := digits_value (by decide : 0 < 105) small
  rw [length,eq] at result
  rw [base105,noZeros,List.replicate_zero,List.nil_append]
  exact result.symm

theorem renderer (chain : UInt16) (ok : valid bs = true) :
    nativeText chain bs = render chain bs := by
  rw [nativeText,exact_body ok]; rfl

theorem checked (chain : UInt16) (ok : valid bs = true) :
    I105Payload.Projection.native chain (nativeText chain bs) = some bs := by
  rw [renderer chain ok,I105Payload.native_eq]
  exact I105.round_trip chain ok

theorem authority (chain : UInt16) (pk : SigningBoundary.Seed) :
    nativeText chain (AccountHeader.identifier pk.val) = Authority.Projection.authority chain pk ∧
    I105Readings.Projection.decode chain (nativeText chain (AccountHeader.identifier pk.val)) =
      some (AccountHeader.identifier pk.val) := by
  have same := renderer chain (I105.ed_valid pk.val)
  exact ⟨same,(Authority.read_iff.mpr same).trans (SignerCommitment.header_derivation pk)⟩

end SoraSwap.I105Horner
