/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LedgerScale

/-!
Numeric string leaves after JSON decoding. Integers must fit the signed
V1 pointer frame. Decimals and quantities constrain the mantissa before
conversion to units of 10⁻²⁸. Asset-specific scale checks remain separate.
-/
namespace SoraSwap.AssetNumber

set_option exponentiation.threshold 512

abbrev Fits (m : Int) := -(2 ^ 511) ≤ m ∧ m < 2 ^ 511

def digits (ds : List Char) : Option Nat :=
  if ds ≠ [] ∧ ds.all Char.isDigit then some (Nat.ofDigitChars 10 ds 0) else none

def signed (cs : List Char) : Option Int :=
  if cs.head? = some '-' then (digits cs.tail).map (fun n => -(n : Int))
  else (digits cs).map Int.ofNat

def integer (s : String) : Option Int := do
  let m ← signed s.toList
  if Fits m ∧ m.repr = s then some m else none

/-- Candidate mantissa and number of fractional digits, before checking
    that the spelling is canonical. -/
def parts (s : String) : Option (Int × Nat) :=
  match s.toList.splitOn '.' with
  | [a] => (signed a).map (·,0)
  | [a,b] => (signed (a ++ b)).map (·,b.length)
  | _ => none

def magnitude (q : Nat) : String :=
  let whole := (q / 10^28).repr
  let frac := q % 10^28
  if frac = 0 then whole else
    let digits := frac.repr.toList
    let tail := (digits.reverse.dropWhile (· == '0')).reverse
    whole ++ "." ++ String.ofList (List.replicate (28 - digits.length) '0' ++ tail)

def render (z : Int) : String :=
  if 0 ≤ z then magnitude z.natAbs else "-" ++ magnitude z.natAbs

def decimal (s : String) : Option Int := do
  let p ← parts s
  let z := p.1 * 10 ^ (28 - p.2)
  if Fits p.1 ∧ p.2 ≤ 28 ∧ render z = s then some z else none

def quantity (s : String) : Option Nat := do
  let z ← decimal s
  if 0 ≤ z then some z.toNat else none

variable {s t : String} {z : Int} {q : Nat}

theorem signed_repr (i : Int) : signed i.repr.toList = some i := by
  have read (m : Nat) : digits (Nat.toDigits 10 m) = some m := by
    have valid : (Nat.toDigits 10 m).all Char.isDigit = true :=
      List.all_eq_true.mpr fun _ mem => Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
    simp [digits,Nat.toDigits_ne_nil,valid,Nat.ofDigitChars_ten_toDigits]
  rw [Int.repr_eq_ite]
  split
  · rename_i h
    have pos : (Nat.toDigits 10 i.toNat).head? ≠ some '-' := by
      intro bad
      have invalid := Nat.isDigit_of_mem_toDigits (by decide) (by decide) (List.mem_of_mem_head? bad)
      contradiction
    rw [signed,Nat.toList_repr,ite_eq_right pos,read]
    exact congrArg some (Int.toNat_of_nonneg h)
  · rw [String.toList_append,Nat.toList_repr]
    change (digits (Nat.toDigits 10 (-i).toNat)).map (fun n => -(n : Int)) = some i
    rw [read]
    simp; omega

theorem integer_exact : integer s = some z ↔ Fits z ∧ z.repr = s := by
  constructor
  · intro ok
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp ok
    split at h
    · cases h; assumption
    · contradiction
  · rintro ⟨bound,rfl⟩
    rw [integer,signed_repr]
    exact ite_eq_left ⟨bound,rfl⟩

theorem integer_unique (a : integer s = some z) (b : integer t = some z) : s = t :=
  (integer_exact.mp a).2.symm.trans (integer_exact.mp b).2

theorem decimal_exact : decimal s = some z ↔
    (∃ m scale, parts s = some (m,scale) ∧ Fits m ∧ scale ≤ 28 ∧ z = m * 10 ^ (28 - scale)) ∧
    render z = s := by
  constructor
  · intro ok
    obtain ⟨⟨m,d⟩,read,h⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at h
    split at h
    · rename_i good
      cases h
      exact ⟨⟨m,d,read,good.1,good.2.1,rfl⟩,good.2.2⟩
    · contradiction
  · rintro ⟨⟨m,d,read,bound,scale,rfl⟩,text⟩
    rw [decimal,read]
    exact ite_eq_left ⟨bound,scale,text⟩

theorem decimal_unique (a : decimal s = some z) (b : decimal t = some z) : s = t :=
  (decimal_exact.mp a).2.symm.trans (decimal_exact.mp b).2

theorem quantity_decimal : quantity s = some q ↔ decimal s = some (q : Int) := by
  cases h : decimal s with
  | none => simp [quantity,h]
  | some z =>
    simp only [quantity,h,Option.bind_eq_bind,Option.bind_some,Option.some.injEq]
    split <;> simp <;> omega

theorem quantity_exact (ok : quantity s = some q) :
    ∃ m d : Nat, parts s = some ((m : Int),d) ∧ m < 2^511 ∧ d ≤ 28 ∧
      q = m * 10^(28 - d) ∧ magnitude q = s := by
  obtain ⟨⟨m,d,read,bound,scale,eq⟩,text⟩ := decimal_exact.mp (quantity_decimal.mp ok)
  cases m with
  | ofNat m =>
    refine ⟨m,d,read,Int.ofNat_lt.mp bound.2,scale,Int.ofNat_inj.mp eq,?_⟩
    simpa [render] using text
  | negSucc k =>
    have neg := Int.mul_neg_of_neg_of_pos (Int.negSucc_lt_zero k)
      (Int.pow_pos (m := 28 - d) (show (0 : Int) < 10 by decide))
    omega

theorem quantity_scale (ok : quantity s = some q) : ∃ d, LedgerScale.AtScale d q := by
  obtain ⟨m,d,_,bound,scale,rfl,_⟩ := quantity_exact ok
  refine ⟨d,scale,m,bound,?_⟩
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel scale]

theorem quantity_unique (a : quantity s = some q) (b : quantity t = some q) : s = t :=
  decimal_unique (quantity_decimal.mp a) (quantity_decimal.mp b)

theorem integer_repr (i : Int) : integer i.repr = if Fits i then some i else none := by
  rw [integer,signed_repr]
  simp only [Option.bind_eq_bind,Option.bind_some,and_true]

theorem decimal_repr (i : Int) :
    decimal i.repr = if Fits i then some (i * 10^28) else none := by
  have whole : '.' ∉ i.repr.toList := by
    have digitsOnly (n : Nat) : '.' ∉ Nat.toDigits 10 n := by
      intro mem
      have bad := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
      contradiction
    rw [Int.repr_eq_ite]
    split
    · rw [Nat.toList_repr]; exact digitsOnly _
    · rw [String.toList_append,Nat.toList_repr]
      exact fun h => (List.mem_append.mp h).elim (by decide +kernel) (digitsOnly _)
  have text : render (i * 10^28) = i.repr := by
    have mag : magnitude (i * 10^28).natAbs = i.natAbs.repr := by
      rw [Int.natAbs_mul]
      change magnitude (i.natAbs * 10^28) = _
      simp [magnitude,Nat.mul_div_cancel _ (by decide : 0 < 10^28)]
    rw [render,mag,Int.repr_eq_ite]
    split <;> split <;> first | omega | congr 1 <;> omega | congr 2 <;> omega
  have read : parts i.repr = some (i,0) := by
    simp only [parts,List.splitOn_eq_singleton whole,signed_repr,Option.map_some]
  rw [decimal,read]
  simp only [Option.bind_eq_bind,Option.bind_some,Nat.sub_zero,text,Nat.zero_le,and_true]

theorem quantity_repr (m : Nat) :
    quantity m.repr = if m < 2^511 then some (m * 10^28) else none := by
  change quantity (m : Int).repr = _
  rw [quantity,decimal_repr]
  have bound : Fits (m : Int) ↔ m < 2^511 := by unfold Fits; omega
  by_cases h : m < 2^511
  · rw [ite_eq_left (bound.mpr h),ite_eq_left h]
    change (if 0 ≤ (m : Int) * 10^28 then some (m * 10^28) else none) = _
    exact ite_eq_left (by omega)
  · rw [ite_eq_right (mt bound.mp h),ite_eq_right h]
    rfl

theorem limits :
    quantity (2^511 - 1 : Nat).repr = some ((2^511 - 1) * 10^28) ∧
    quantity (2^511 : Nat).repr = none ∧
    decimal (-(2^511) : Int).repr = some (-(2^511) * 10^28) ∧
    decimal (-(2^511) - 1 : Int).repr = none ∧
    integer (-(2^511) : Int).repr = some (-(2^511)) ∧
    integer (2^511 : Int).repr = none := by
  rw [quantity_repr,quantity_repr,decimal_repr,decimal_repr,integer_repr,integer_repr]
  decide +kernel

theorem one : quantity "1" = some (10^28) := by decide +kernel

theorem fractions :
    quantity "0" = some 0 ∧ quantity "1.25" = some (125 * 10^26) ∧
    decimal "-0.003" = some (-(3 * 10^25)) ∧ integer "-7" = some (-7) ∧
    quantity "0.0000000000000000000000000001" = some 1 := by
  decide +kernel

theorem rejected :
    quantity "-1" = none ∧ decimal "-0" = none ∧ decimal "01" = none ∧
    decimal "1.00" = none ∧ decimal "1." = none ∧ decimal ".1" = none ∧
    decimal "0.00000000000000000000000000001" = none ∧
    decimal "1e3" = none ∧ decimal "+3" = none ∧ decimal " 3" = none ∧
    integer "-0" = none ∧ integer "1.2" = none := by
  decide +kernel

end SoraSwap.AssetNumber
