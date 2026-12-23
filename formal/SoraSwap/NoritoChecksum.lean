/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedHash

/-! The reflected CRC-64/XZ register in the Norito V1 numeric header. -/
namespace SoraSwap.NoritoChecksum

abbrev Bytes := List UInt8
abbrev W := BitVec 64

def polynomial : W := 0xc96c5795d7870f42
def mask : W := 0xffffffffffffffff

def advance (r : W) : W :=
  if r.getLsbD 0 then (r >>> 1) ^^^ polynomial else r >>> 1

def bits (r : W) : Nat → W
  | 0 => r
  | n+1 => advance (bits r n)

def step (r : W) (b : UInt8) := bits (r ^^^ BitVec.ofNat 64 b.toNat) 8

def crc (xs : Bytes) := (xs.foldl step mask) ^^^ mask

def little (k n : Nat) := (SeedHash.encode k n).reverse
def read (bs : Bytes) := SeedHash.decode bs.reverse

def field (xs : Bytes) := little 8 (crc xs).toNat

def ByteStep (r : W) (b : UInt8) (z : W) :=
  ∃ u : Nat → W, u 0 = r ^^^ BitVec.ofNat 64 b.toNat ∧
    (∀ i < 8, u (i+1) = if (u i).getLsbD 0 then
      ((u i) >>> 1) ^^^ polynomial else (u i) >>> 1) ∧ u 8 = z

inductive Run : W → Bytes → W → Prop
  | nil (r : W) : Run r [] r
  | cons {r s t : W} {b : UInt8} {xs : Bytes} (head : ByteStep r b s)
      (tail : Run s xs t) : Run r (b::xs) t

variable {r z : W} {b : UInt8} {xs ys out : Bytes} {k n : Nat}

theorem byte : ByteStep r b z ↔ step r b = z := by
  constructor
  · rintro ⟨u,base,more,last⟩
    have eq (i : Nat) (bound : i ≤ 8) : bits (r ^^^ BitVec.ofNat 64 b.toNat) i = u i := by
      induction i with
      | zero => exact base.symm
      | succ i ih => rw [bits,ih (by omega),more i bound]; rfl
    exact (eq 8 (by decide)).trans last
  · intro eq
    exact ⟨_,rfl,fun _ _ => rfl,eq⟩

theorem run : Run r xs z ↔ xs.foldl step r = z := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons head _ ih => rw [List.foldl_cons,byte.mp head,ih]
  · rintro rfl
    induction xs generalizing r with
    | nil => exact .nil _
    | cons b xs ih => exact .cons (byte.mpr rfl) ih

theorem length (k n : Nat) : (little k n).length = k := by
  simp only [little,List.length_reverse,SeedHash.encode_length]

theorem roundtrip (ok : n < 256^k) : read (little k n) = n := by
  rw [read,little,List.reverse_reverse,SeedHash.decode_encode ok]

theorem field_size (xs : Bytes) : (field xs).length = 8 :=
  length 8 _

theorem recovered (xs : Bytes) : read (field xs) = (crc xs).toNat :=
  roundtrip (crc xs).isLt

theorem correct : field xs = out ↔
    ∃ z, Run mask xs z ∧ out = little 8 (z ^^^ mask).toNat := by
  simp only [run,field,crc]
  constructor
  · intro eq; exact ⟨_,rfl,eq.symm⟩
  · rintro ⟨_,rfl,rfl⟩; rfl

theorem append : crc (xs ++ ys) = ys.foldl step (xs.foldl step mask) ^^^ mask := by
  rw [crc,List.foldl_append]

theorem standard : crc [] = 0 ∧
    crc "123456789".toUTF8.data.toList = 0x995dc9bbdf1939fa := by decide +kernel

end SoraSwap.NoritoChecksum
