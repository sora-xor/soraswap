/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetNumber

/-!
Round trips for the public asset quantity codec. The formatter pads the
fraction to 28 digits and removes trailing zeroes. The remaining mantissa
is minimal among the exact decimal representations at admissible scales.
Consequently every quantity fitting at a ledger scale fits when printed.
-/
namespace SoraSwap.AssetMagnitude
open AssetNumber (magnitude parts signed digits quantity render)
open LedgerScale (AtScale)

set_option exponentiation.threshold 512

private theorem digitsOf (n : Nat) : (Nat.toDigits 10 n).all Char.isDigit = true :=
  List.all_eq_true.mpr fun _ mem => Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem

private theorem noPoint {ds : List Char} (valid : ds.all Char.isDigit = true) :
    '.' ∉ ds := by
  intro h
  have bad := List.all_eq_true.mp valid _ h
  contradiction

private theorem unsigned {ds : List Char} (valid : ds.all Char.isDigit = true)
    (nonempty : ds ≠ []) : signed ds = some ↑(Nat.ofDigitChars 10 ds 0) := by
  have pos : ds.head? ≠ some '-' := by
    intro h
    have bad := List.all_eq_true.mp valid _ (List.mem_of_mem_head? h)
    contradiction
  simp [signed,digits,pos,nonempty,valid]

private theorem parseFraction (whole : Nat) {ds : List Char}
    (valid : ds.all Char.isDigit = true) :
    parts (whole.repr ++ "." ++ String.ofList ds) =
      some (↑(Nat.ofDigitChars 10 (Nat.toDigits 10 whole ++ ds) 0),ds.length) := by
  have all : (Nat.toDigits 10 whole ++ ds).all Char.isDigit = true := by
    simp [digitsOf,valid]
  simp only [parts,String.toList_append,Nat.toList_repr,String.toList_ofList,
    show ".".toList = ['.'] from rfl,List.append_assoc,List.cons_append,List.nil_append]
  rw [List.splitOn_append_cons_self_of_not_mem (noPoint (digitsOf whole)),
    List.splitOn_eq_singleton (noPoint valid)]
  simp only [unsigned all (by simp),Option.map_some]

private theorem dropZeros (xs : List Char) :
    ∃ k, xs = List.replicate k '0' ++ xs.dropWhile (· == '0') := by
  induction xs with
  | nil => exact ⟨0,rfl⟩
  | cons c cs ih =>
    rw [List.dropWhile_cons]
    by_cases zero : c = '0'
    · subst c
      obtain ⟨k,h⟩ := ih
      exact ⟨k+1,by simpa [List.replicate_succ] using h⟩
    · exact ⟨0,by simp [zero]⟩

private def trim (ds : List Char) := (ds.reverse.dropWhile (· == '0')).reverse

private theorem trailing (ds : List Char) :
    ∃ k, ds = trim ds ++ List.replicate k '0' := by
  obtain ⟨k,h⟩ := dropZeros ds.reverse
  exact ⟨k,by simpa [trim] using congrArg List.reverse h⟩

private theorem lastDigit {ds : List Char} (nz : trim ds ≠ []) :
    ∃ ys c, trim ds = ys ++ [c] ∧ c ≠ '0' := by
  have h := List.head?_dropWhile_not (· == '0') ds.reverse
  unfold trim at nz ⊢
  cases e : ds.reverse.dropWhile (· == '0') with
  | nil => simp [e] at nz
  | cons c ys =>
    exact ⟨ys.reverse,c,by simp,by simpa [e] using h⟩

private theorem nonzeroDigit {c : Char} (digit : c.isDigit = true) (nz : c ≠ '0')
    (ds : List Char) : ¬ 10 ∣ Nat.ofDigitChars 10 (ds ++ [c]) 0 := by
  have facts : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le,
      UInt32.le_iff_toNat_le] at digit
    exact digit
  have ne : c.toNat ≠ 48 := fun h => nz (Char.toNat_inj.mp h)
  rw [Nat.ofDigitChars_append,Nat.ofDigitChars_cons,Nat.ofDigitChars_nil]
  change ¬ 10 ∣ 10 * _ + (c.toNat - 48)
  omega

/-- Restoring the removed zeroes gives a 28-place fraction. The zeros
at the left of the fraction are significant for the whole part. -/
private theorem fullWidth {whole frac : Nat} {ds : List Char}
    (bound : frac < 10^28)
    (shape : ds = List.replicate (28 - (Nat.toDigits 10 frac).length) '0' ++
        Nat.toDigits 10 frac) :
    ds.length = 28 ∧
      Nat.ofDigitChars 10 (Nat.toDigits 10 whole ++ ds) 0 = 10^28 * whole + frac := by
  have short : (Nat.toDigits 10 frac).length ≤ 28 :=
    (Nat.length_toDigits_le_iff (by decide) (by decide)).mpr bound
  have len : ds.length = 28 := by
    rw [shape,List.length_append,List.length_replicate,Nat.sub_add_cancel short]
  refine ⟨len,?_⟩
  rw [Nat.ofDigitChars_append,Nat.ofDigitChars_ten_toDigits,
    Nat.ofDigitChars_eq_ofDigitChars_zero,len]
  rw [shape,Nat.ofDigitChars_append,Nat.ofDigitChars_replicate_zero,Nat.mul_zero,
    Nat.ofDigitChars_ten_toDigits]

private theorem fractional {whole frac : Nat} (bound : frac < 10^28) (nz : frac ≠ 0) :
    let ds := Nat.toDigits 10 frac
    let tail := List.replicate (28 - ds.length) '0' ++ trim ds
    let m := Nat.ofDigitChars 10 (Nat.toDigits 10 whole ++ tail) 0
    tail.all Char.isDigit = true ∧ tail.length ≤ 28 ∧
      10^28 * whole + frac = m * 10^(28 - tail.length) ∧ ¬ 10 ∣ m := by
  let ds := Nat.toDigits 10 frac
  let pad := List.replicate (28 - ds.length) '0'
  let tail := pad ++ trim ds
  obtain ⟨k,split⟩ := trailing ds
  have joined : tail ++ List.replicate k '0' = pad ++ ds := by
    rw [show tail = pad ++ trim ds from rfl,List.append_assoc,← split]
  obtain ⟨len,value⟩ := fullWidth (whole := whole) bound joined
  rw [List.length_append,List.length_replicate] at len
  have valid : tail.all Char.isDigit = true := by
    have all : (tail ++ List.replicate k '0').all Char.isDigit = true := by
      rw [joined,List.all_append]
      have zeros : pad.all Char.isDigit = true := by
        apply List.all_eq_true.mpr
        intro c seen
        have eq : c = '0' := (List.mem_replicate.mp seen).2
        rw [eq]
        rfl
      rw [zeros,Bool.true_and]
      exact digitsOf frac
    rw [List.all_append,Bool.and_eq_true] at all
    exact all.1
  have nonempty : trim ds ≠ [] := by
    intro empty
    rw [empty,List.nil_append] at split
    have h : Nat.ofDigitChars 10 ds 0 = frac := Nat.ofDigitChars_ten_toDigits
    rw [split,Nat.ofDigitChars_replicate_zero,Nat.mul_zero] at h
    exact nz h.symm
  refine ⟨valid,show tail.length ≤ 28 by omega,?_,?_⟩
  · rw [← List.append_assoc,Nat.ofDigitChars_append,Nat.ofDigitChars_replicate_zero] at value
    rw [← value,Nat.mul_comm (10^k),show 28 - tail.length = k by omega]
  · obtain ⟨ys,c,last,nonzero⟩ := lastDigit nonempty
    have h : c.isDigit = true := List.all_eq_true.mp valid c
      (List.mem_append_right _ (by rw [last]; simp))
    change ¬ 10 ∣ Nat.ofDigitChars 10 (Nat.toDigits 10 whole ++ (pad ++ trim ds)) 0
    rw [last,← List.append_assoc,← List.append_assoc]
    exact nonzeroDigit h nonzero _

/-- The amount equals the printed mantissa times its exact decimal tick.
A nonintegral value has no removable decimal zero. -/
theorem normalized (q : Nat) :
    ∃ m d : Nat, parts (magnitude q) = some (↑m,d) ∧ d ≤ 28 ∧
      q = m * 10^(28-d) ∧ (d = 0 ∨ ¬ 10 ∣ m) := by
  have eq := Nat.div_add_mod q (10^28)
  by_cases whole : q % 10^28 = 0
  · refine ⟨q / 10^28,0,?_,by decide,?_,Or.inl rfl⟩
    · have h := digitsOf (q / 10^28)
      simp only [magnitude,ite_eq_left whole,parts,Nat.toList_repr,
        List.splitOn_eq_singleton (noPoint h),unsigned h Nat.toDigits_ne_nil,
        Nat.ofDigitChars_ten_toDigits,Option.map_some]
    · rw [whole,Nat.add_zero,Nat.mul_comm] at eq
      exact eq.symm
  · obtain ⟨valid,len,value,reduced⟩ := fractional (whole := q / 10^28)
      (Nat.mod_lt q (by decide : 0 < 10^28)) whole
    refine ⟨_,_,?_,len,eq.symm.trans value,Or.inr reduced⟩
    simp only [magnitude,ite_eq_right whole,Nat.toList_repr]
    exact parseFraction _ valid

/-- Compare an exact representation at any other scale with the printed
one. Extra fractional positions multiply the integer mantissa by ten. -/
theorem minimal {q m d a b : Nat}
    (scale : d ≤ 28) (value : q = m * 10^(28-d)) (reduced : d = 0 ∨ ¬ 10 ∣ m)
    (other : a * 10^28 = q * 10^b) : d ≤ b ∧ m ≤ a := by
  have eq : a * 10^d = m * 10^b := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < 10^(28-d) from Nat.pow_pos (by decide))
    rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le scale,other,
      Nat.mul_right_comm m,← value]
  have width : d ≤ b := by
    by_cases fits : d ≤ b
    · exact fits
    have more : d = (d-b-1)+1+b := by omega
    have cancel : a * 10^((d-b-1)+1) = m := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < 10^b from Nat.pow_pos (by decide))
      rw [Nat.mul_assoc,← Nat.pow_add,← more,eq]
    have trailingZero : 10 ∣ m := by
      rw [← cancel,Nat.pow_succ,← Nat.mul_assoc]
      exact Nat.dvd_mul_left _ _
    exact False.elim ((reduced.resolve_left (by omega)) trailingZero)
  refine ⟨width,Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide : 0 < 10) (n := d))⟩
  rw [eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) width)

variable {q d : Nat}

/-- No extra bound on the expanded scale-28 amount is needed. It
suffices that the asset's own integer mantissa fits the signed frame. -/
theorem atScale (fits : AtScale d q) : quantity (magnitude q) = some q := by
  obtain ⟨_,a,small,exactValue⟩ := fits
  obtain ⟨m,s,read,scale,value,reduced⟩ := normalized q
  have bound := Nat.lt_of_le_of_lt (minimal scale value reduced exactValue).2 small
  apply AssetNumber.quantity_decimal.mpr
  apply AssetNumber.decimal_exact.mpr
  refine ⟨⟨↑m,s,read,?_,scale,?_⟩,?_⟩
  · unfold AssetNumber.Fits
    omega
  · exact congrArg Int.ofNat value
  · simp [render]

theorem roundtrip (small : q < 2^511) : quantity (magnitude q) = some q :=
  atScale (d := 28) ⟨Nat.le_refl _,q,small,rfl⟩

theorem roundtrip_iff : quantity (magnitude q) = some q ↔ ∃ scale, AtScale scale q :=
  ⟨AssetNumber.quantity_scale,fun ⟨_,ok⟩ => atScale ok⟩

/-- The formatting function is injective even for quantities outside the
permitted mantissa range. -/
theorem injective {r : Nat} (same : magnitude q = magnitude r) : q = r := by
  obtain ⟨m,b,left,_,a,_⟩ := normalized q
  obtain ⟨k,c,right,_,z,_⟩ := normalized r
  rw [same,right] at left
  obtain ⟨eq,rfl⟩ := Prod.mk.inj (Option.some.inj left)
  exact a.trans ((congrArg (fun n => n * 10^(28-c)) (Int.ofNat_inj.mp eq).symm).trans z.symm)

theorem parsed {r : Nat} :
    quantity (magnitude q) = some r ↔ q = r ∧ ∃ scale, AtScale scale q := by
  constructor
  · intro ok
    obtain ⟨_,_,_,_,_,_,repr⟩ := AssetNumber.quantity_exact ok
    have eq := injective repr.symm
    exact ⟨eq,roundtrip_iff.mp (eq.symm ▸ ok)⟩
  · rintro ⟨rfl,possible⟩
    exact roundtrip_iff.mpr possible

open Ledger (Op State Admit run step)
open LedgerScale (amount FitsTrace)

variable {n : Nat} {s t : State n} {auth : Admit n} {op : Op n} {ops : List (Op n)}

private theorem before {left right : List (Op n)}
    (ok : run auth s (left ++ op :: right) = some t) :
    ∃ u v, run auth s left = some u ∧ step auth u op = some v := by
  induction left generalizing s with
  | nil =>
    obtain ⟨v,done,_⟩ := Option.bind_eq_some_iff.mp ok
    exact ⟨s,v,rfl,done⟩
  | cons first rest ih =>
    obtain ⟨middle,firstStep,later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨u,v,past,done⟩ := ih later
    exact ⟨u,v,Option.bind_eq_some_iff.mpr ⟨middle,firstStep,past⟩,done⟩

/-- One proof covers each committed amount under either the static
budget or the dynamic ledger check that provides a FitsTrace. -/
theorem operation {sc : Ledger.Asset → Nat}
    (fits : FitsTrace sc auth s ops) (ok : run auth s ops = some t) (member : op ∈ ops) :
    quantity (magnitude (amount op.action)) = some (amount op.action) := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem member
  obtain ⟨u,v,past,done⟩ := before ok
  exact atScale (fits left op right u v rfl past done).1

end SoraSwap.AssetMagnitude
