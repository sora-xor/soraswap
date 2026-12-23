/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliverySchema

/-! Compact field lengths up to three octets for the return channel.
The serializer is used only below 2^21 bytes. This includes every
field of every accepted V1 return, including the vector of atoms. -/
namespace SoraSwap.CodeC10ReturnWire
open NoritoChecksum (Bytes little read)

def ceiling : Nat := 2097152
def width (n : Nat) := if n < 128 then 1 else if n < 16384 then 2 else 3

def prefixBytes (n : Nat) : Bytes :=
  if n < 16384 then CompactField.prefixBytes n else
    [(128+n%128).toUInt8,(128+(n/128)%128).toUInt8,(n/16384).toUInt8]

def pack (bs : Bytes) := prefixBytes bs.length ++ bs
def packed (n : Nat) := width n + n

def split (bs : Bytes) : Bytes × Bytes :=
  let x := (bs.headD 0).toNat
  let y := (bs[1]?.getD 0).toNat
  if x < 128 ∨ y < 128 then CompactField.split bs else
    let z := (bs[2]?.getD 0).toNat
    let n := x-128 + (y-128)*128 + z*16384
    ((bs.drop 3).take n,(bs.drop 3).drop n)

variable {n : Nat} {xs : Bytes}

theorem bounds (n : Nat) : n+1 ≤ packed n ∧ packed n ≤ n+3 := by
  unfold packed width
  split
  · omega
  · split <;> omega

theorem prefixLength (n : Nat) : (prefixBytes n).length = width n := by
  unfold prefixBytes width
  split
  · rename_i small
    simp [CompactField.size]
  · rename_i big
    simp [show ¬n < 128 by omega]

theorem length (xs : Bytes) : (pack xs).length = packed xs.length := by
  rw [pack,List.length_append,prefixLength,packed]

theorem short (bound : xs.length < 16384) : pack xs = CompactField.pack xs := by
  simp [pack,prefixBytes,bound,CompactField.pack]

theorem small (bound : xs.length < 16384) (tail : Bytes) :
    split (pack xs ++ tail) = (xs,tail) := by
  rw [short bound,split]
  dsimp only
  have range (k : Nat) (h : k < 256) : k.toUInt8.toNat = k := Nat.mod_eq_of_lt h
  split
  · exact CompactField.separated bound _
  · rename_i h
    unfold CompactField.pack CompactField.prefixBytes at h
    split at h
    · rename_i lt
      apply False.elim
      apply h
      left
      change xs.length.toUInt8.toNat < 128
      rw [range _ (by omega)]
      exact lt
    · apply False.elim
      apply h
      right
      change (xs.length/128).toUInt8.toNat < 128
      rw [range _ (by omega)]
      omega

theorem separated (bound : xs.length < ceiling) (tail : Bytes) :
    split (pack xs ++ tail) = (xs,tail) := by
  by_cases tiny : xs.length < 16384
  · exact small tiny tail
  have range (k : Nat) (h : k < 256) : k.toUInt8.toNat = k := Nat.mod_eq_of_lt h
  unfold ceiling at bound
  rw [pack,prefixBytes,ite_eq_right tiny]
  let a := 128+xs.length%128
  let b := 128+(xs.length/128)%128
  let c := xs.length/16384
  let x := a.toUInt8.toNat
  let y := b.toUInt8.toNat
  let z := c.toUInt8.toNat
  let n := x-128+(y-128)*128+z*16384
  change (if x < 128 ∨ y < 128 then _ else ((xs++tail).take n,(xs++tail).drop n)) = _
  have first : x = a := range _ (by unfold a; omega)
  have second : y = b := range _ (by unfold b; omega)
  have last : z = c := range _ (by unfold c; omega)
  have size : n = xs.length := by simp only [n,first,second,last,a,b,c]; omega
  rw [ite_eq_right (by unfold a at first; unfold b at second; omega),size,
    List.take_left,List.drop_left]

end SoraSwap.CodeC10ReturnWire
