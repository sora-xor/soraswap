/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoritoChecksum

/-! Byte consumption for the two uncompressed numeric V1 layouts.
The checks read the header fields and checksum before reading any
typed body. All sizes are little endian. -/
namespace SoraSwap.NumericWire
open NoritoChecksum (Bytes little read field crc)

def expect (pattern bs : Bytes) : Option Bytes :=
  if bs.take pattern.length = pattern then some (bs.drop pattern.length) else none

def word (n : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  if n ≤ bs.length then some (read (bs.take n),bs.drop n) else none

variable {bs mark rest body schema : Bytes} {n v max : Nat} {flag : UInt8}

theorem expected : expect mark bs = some rest ↔ bs = mark ++ rest := by
  unfold expect
  constructor
  · split
    · rename_i good
      rintro eq
      rw [← Option.some.inj eq]
      exact (List.take_append_drop mark.length bs).symm.trans (by rw [good])
    · simp
  · rintro rfl
    simp

theorem consumed : word n bs = some (v,rest) ↔ v < 256^n ∧ bs = little n v ++ rest := by
  unfold word
  constructor
  · split
    · rename_i le
      intro eq
      cases eq
      have good := SeedHash.exact_bytes (bs.take n).reverse
      rw [List.length_reverse,List.length_take,Nat.min_eq_left le] at good
      refine ⟨good.1,?_⟩
      rw [little,NoritoChecksum.read,good.2,List.reverse_reverse,List.take_append_drop]
    · simp
  · rintro ⟨lt,rfl⟩
    rw [ite_eq_left (by simp [NoritoChecksum.length]),List.take_left' (NoritoChecksum.length n _),
      List.drop_left' (NoritoChecksum.length n _),NoritoChecksum.roundtrip lt]

def magic : Bytes := [0x4e,0x52,0x54,0x30,0,0]

def prefixBytes (schema : Bytes) (flag : UInt8) (body : Bytes) :=
  magic ++ schema ++ [0] ++ little 8 body.length ++ field body ++ [flag]

def check (schema : Bytes) (flag : UInt8) (max : Nat) (bs : Bytes) : Option Bytes := do
  if bs.length < 40 ∨ bs.length > max then none else
    let a ← expect magic bs
    let b ← expect schema a
    let c ← expect [0] b
    let (n,d) ← word 8 c
    let (sum,e) ← word 8 d
    let raw ← expect [flag] e
    if 40 + n = bs.length ∧ (crc raw).toNat = sum then some raw else none

theorem header (size : schema.length = 16) : (prefixBytes schema flag body).length = 40 := by
  simp [prefixBytes,magic,size,NoritoChecksum.length,NoritoChecksum.field_size]

theorem accepted (size : schema.length = 16) (small : max < 256^8) :
    check schema flag max bs = some body ↔
      40 + body.length ≤ max ∧ bs = prefixBytes schema flag body ++ body := by
  have len (b : Bytes) := @header b schema flag size
  unfold check
  constructor
  · split
    · simp
    · rename_i bound
      simp only [bind,Option.bind_eq_some_iff,Prod.exists,expected,consumed]
      rintro ⟨a,h₁,b,h₂,c,h₃,n,d,⟨_,h₄⟩,sum,e,⟨_,h₅⟩,raw,h₆,out⟩
      split at out
      · rename_i good
        cases out
        have cut : bs = magic ++ schema ++ [0] ++ little 8 n ++ little 8 sum ++ [flag] ++ body := by
          simp only [h₁,h₂,h₃,h₄,h₅,h₆,List.append_assoc]
        have count := congrArg List.length cut
        simp only [List.length_append,NoritoChecksum.length,magic,List.length_cons,List.length_nil,size] at count
        have matchLength : n = body.length := by omega
        refine ⟨by omega,?_⟩
        rw [cut,matchLength,← good.2,prefixBytes,NoritoChecksum.field]
      · contradiction
  · rintro ⟨limit,rfl⟩
    rw [List.length_append,len,ite_eq_right (by omega)]
    have room : body.length < 256^8 := by omega
    have sum : (crc body).toNat < 256^8 := (crc body).isLt
    let s := [flag] ++ body
    let t := field body ++ s
    let a := little 8 body.length ++ t
    simp only [bind,Option.bind_eq_some_iff,Prod.exists,expected,consumed]
    refine ⟨schema ++ ([0] ++ a),?_,[0] ++ a,rfl,a,rfl,body.length,t,⟨room,rfl⟩,
      (crc body).toNat,s,⟨sum,rfl⟩,body,rfl,ite_eq_left ⟨rfl,rfl⟩⟩
    simp [prefixBytes,a,t,s,List.append_assoc]

end SoraSwap.NumericWire
