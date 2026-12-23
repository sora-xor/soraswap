/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadMetadata
import SoraSwap.PrivateRecord

/-! Byte length of the compact JSON spelling of any string, including
Unicode, quotes, backslashes and escaped control characters. -/
namespace SoraSwap.QuotedSize

open ClientEcho (utf8)
open PayloadMetadata (quoted)
open BodyCodec (escape quote)

def width (xs : List Char) := (utf8 (String.ofList xs)).length

theorem append (xs ys : List Char) : width (xs ++ ys) = width xs + width ys := by
  rw [width,String.ofList_append,show utf8 (String.ofList xs ++ String.ofList ys) =
    utf8 (String.ofList xs) ++ utf8 (String.ofList ys) from PrivateRecord.utf8_append ..,
    List.length_append]
  rfl

theorem cons (c : Char) (xs : List Char) : width (c :: xs) = c.utf8Size + width xs := by
  have size : width [c] = c.utf8Size := by
    change (String.singleton c).utf8ByteSize = _
    rw [String.utf8ByteSize_singleton]
  exact (append [c] xs).trans (by rw [size])

theorem plain (c : Char) (ok : 32 ≤ c.toNat) : width (escape c) ≤ 2 * c.utf8Size := by
  have h := Char.utf8Size_pos c
  have slash : ('\\' : Char).utf8Size = 1 := rfl
  have nil : width [] = 0 := rfl
  rw [escape,ite_eq_right (Nat.not_lt.mpr ok)]
  split <;> simp only [cons,slash,nil] <;> omega

theorem single (c : Char) : width (escape c) ≤ 6 := by
  by_cases lt : c.toNat < 32
  · have tab : ∀ i : Fin 32, width (escape (Char.ofNat i.val)) ≤ 6 := by decide +kernel
    simpa only [Char.ofNat_toNat] using tab ⟨c.toNat,lt⟩
  · have hi := Char.utf8Size_le_four c
    have slash : ('\\' : Char).utf8Size = 1 := rfl
    have nil : width [] = 0 := rfl
    rw [escape,ite_eq_right lt]
    split <;> simp only [cons,slash,nil] <;> omega

theorem wrapping (s : String) : (quoted s).length = width (s.toList.flatMap escape) + 2 := by
  change width (quote s) = _
  rw [quote,cons,append,show width ['"'] = 1 from rfl,show ('"' : Char).utf8Size = 1 from rfl]
  omega

theorem printable (s : String) (ok : ∀ c ∈ s.toList, 32 ≤ c.toNat) :
    (quoted s).length ≤ 2 * (utf8 s).length + 2 := by
  have go (xs : List Char) (h : ∀ c ∈ xs, 32 ≤ c.toNat) :
      width (xs.flatMap escape) ≤ 2 * width xs := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons c xs ih =>
      rw [List.flatMap_cons,append,cons,Nat.mul_add]
      exact Nat.add_le_add (plain c (h c List.mem_cons_self))
        (ih fun x mem => h x (List.mem_cons_of_mem _ mem))
  rw [wrapping]
  exact Nat.add_le_add_right (by simpa only [width,String.ofList_toList] using go s.toList ok) _

theorem chars (s : String) : (quoted s).length ≤ 6 * s.toList.length + 2 := by
  have go (xs : List Char) : width (xs.flatMap escape) ≤ 6 * xs.length := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons c xs ih =>
      rw [List.flatMap_cons,append,List.length_cons]
      have := single c
      omega
  rw [wrapping]
  exact Nat.add_le_add_right (go _) _

theorem bound (s : String) : (quoted s).length ≤ 6 * (utf8 s).length + 2 := by
  have go (xs : List Char) : xs.length ≤ width xs := by
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons c xs ih =>
      rw [List.length_cons,cons]
      have := Char.utf8Size_pos c
      omega
  have h := go s.toList
  rw [width,String.ofList_toList] at h
  have := chars s
  omega

end SoraSwap.QuotedSize
