/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EdBytes

/-! The endpoint operations in curve25519-dalek 5.0.0 on little-endian
    bytes, for the canonical affine coordinates supplied by the caller. -/
namespace SoraSwap.DalekBytes
open SigningBoundary (Seed)
open EdBytes (little scalar encode)

theorem high (x : UInt8) : ((x &&& 127) ||| 64) = ((x &&& 63) ||| 64) := by
  have table : ∀ i : Fin 256,
      ((i.val.toUInt8 &&& 127) ||| 64) = ((i.val.toUInt8 &&& 63) ||| 64) := by
    decide +kernel
  have h := table ⟨x.toNat,x.toNat_lt⟩
  simpa only [show x.toNat.toUInt8 = x from UInt8.ofNat_toNat] using h

theorem clamp (seed : Seed) :
    ∃ a b xs, xs.length = 30 ∧
      (SeedHash.digest seed).take 32 = a :: (xs ++ [b]) ∧
      scalar seed = little ((a &&& 248) :: (xs ++ [((b &&& 127) ||| 64)])) := by
  obtain ⟨a,b,xs,len,eq,ok⟩ := EdBytes.bytes seed
  exact ⟨a,b,xs,len,eq,by rw [high,ok]⟩

def tag (x : Nat) (b : UInt8) := b ^^^ ((x % 2).toUInt8 <<< 7)

theorem tagged (x : Nat) {b : UInt8} (lo : b.toNat < 128) :
    (tag x b).toNat = b.toNat + 128 * (x % 2) := by
  have table : ∀ i : Fin 128, ∀ j : Fin 2,
      (i.val.toUInt8 ^^^ (j.val.toUInt8 <<< 7)).toNat = i.val + 128 * j.val := by
    decide +kernel
  have h := table ⟨b.toNat,lo⟩ ⟨x % 2,by omega⟩
  simpa only [tag,show b.toNat.toUInt8 = b from UInt8.ofNat_toNat] using h

theorem equal {as bs : List UInt8} (len : as.length = bs.length) (eq : little as = little bs) :
    as = bs := by
  have first := (SeedHash.exact_bytes as.reverse).2
  have second := (SeedHash.exact_bytes bs.reverse).2
  unfold little at eq
  rw [List.length_reverse,len,eq,← List.length_reverse (as := bs)] at first
  exact List.reverse_inj.mp (first.symm.trans second)

theorem represent (x y : Nat) (bound : y < 2^255) (bs : List UInt8)
    (len : bs.length = 32) (original : little bs = y) :
    ∃ (front : List UInt8) (last : UInt8), front.length = 31 ∧ last.toNat < 128 ∧
      bs = front ++ [last] ∧ (encode x y).val = front ++ [tag x last] := by
  let last := bs[31]'(by omega)
  let front := bs.take 31
  have size : front.length = 31 := by rw [List.length_take,len]; rfl
  have eq : bs = front ++ [last] := by
    unfold front last
    rw [← List.take_succ_eq_append_getElem,List.take_of_length_le (by omega)]
  have value := original
  rw [eq] at value
  rw [EdBytes.little_append,size] at value
  have lo : last.toNat < 128 := by omega
  refine ⟨front,last,size,lo,eq,?_⟩
  apply equal
  · rw [(encode x y).property,List.length_append,List.length_singleton,size]
  have same : little (front ++ [tag x last]) = EdBytes.pack x y := by
    rw [EdBytes.little_append,size,tagged x lo,EdBytes.pack,Nat.mod_eq_of_lt bound]
    omega
  exact (EdBytes.stored x y).trans same.symm

theorem compress (x y : Nat) (bound : y < 2^255) :
    ∃ (front : List UInt8) (last : UInt8), front.length = 31 ∧ last.toNat < 128 ∧
      (SeedHash.encode 32 y).reverse = front ++ [last] ∧
      (encode x y).val = front ++ [tag x last] := by
  apply represent x y bound
  · rw [List.length_reverse,SeedHash.encode_length]
  · rw [little,List.reverse_reverse,SeedHash.decode_encode (by omega)]

end SoraSwap.DalekBytes
