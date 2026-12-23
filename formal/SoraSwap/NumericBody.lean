/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericWire
import SoraSwap.NumericSign
import SoraSwap.NumericFrame
import SoraSwap.NumericCanonical

/-! Parse the mantissa length, signed bytes and optional scale. The
reader consumes the whole body and never calls the text formatter. -/
namespace SoraSwap.NumericBody
open NumericScalar (Kind Scalar Valid)
open NumericCanonical (Canonical)
open NumericWire (word consumed)
open NoritoChecksum (Bytes little)

def integer (bs : Bytes) : Option (Int × Bytes) := do
  let (n,raw) ← word 4 bs
  if n > 64 ∨ n > raw.length then none else
    let m ← NumericSign.parse (raw.take n)
    some (m,raw.drop n)

def scale (k : Kind) (tail : Bytes) : Option Nat :=
  if k = .integer then
    if tail = [] then some 0 else none
  else
    match tail with
    | [d] => if d.toNat ≤ 28 then some d.toNat else none
    | _ => none

def fields (k : Kind) (bs : Bytes) : Option Scalar := do
  let (m,tail) ← integer bs
  let d ← scale k tail
  some ⟨k,m,d⟩

def parse (k : Kind) (bs : Bytes) : Option Scalar := do
  let x ← fields k bs
  if Canonical x then some x else none

variable {bs tail : Bytes} {x : Scalar} {k : Kind} {m : Int} {d : Nat}

theorem mantissa : integer bs = some (m,tail) ↔
    AssetNumber.Fits m ∧ bs = little 4 (Mantissa.encode m).length ++ (Mantissa.encode m ++ tail) := by
  simp only [integer,bind,Option.bind_eq_some_iff,Prod.exists,consumed]
  constructor
  · rintro ⟨n,raw,⟨_,head⟩,seen⟩
    split at seen
    · contradiction
    · rename_i bound
      simp only [Option.bind_eq_some_iff,NumericSign.exact,Option.some.injEq,Prod.mk.injEq] at seen
      obtain ⟨m,⟨fit,value⟩,rfl,rfl⟩ := seen
      have len := congrArg List.length value
      rw [List.length_take,Nat.min_eq_left (by omega)] at len
      exact ⟨fit,by rw [head,len,value,List.take_append_drop]⟩
  · rintro ⟨fit,rfl⟩
    have lim := Mantissa.length fit
    refine ⟨_,_,⟨by omega,rfl⟩,?_⟩
    simp only [List.length_append,ite_eq_right (show ¬ ((Mantissa.encode m).length > 64 ∨
      (Mantissa.encode m).length > (Mantissa.encode m).length + tail.length) by omega),
      List.take_left,List.drop_left]
    rw [NumericSign.exact.mpr ⟨fit,rfl⟩]
    rfl

theorem suffix : scale k tail = some d ↔
    d ≤ 28 ∧ (k = .integer → d = 0) ∧ tail = (if k = .integer then [] else [d.toUInt8]) := by
  unfold scale
  by_cases tag : k = .integer
  · simp only [tag,↓reduceIte]
    split <;> simp_all <;> omega
  simp only [tag,↓reduceIte,false_implies,true_and]
  constructor
  · cases tail with
    | nil => simp
    | cons d rest =>
      cases rest with
      | nil =>
        simp only
        split
        · intro eq
          cases eq
          exact ⟨by assumption,by simp⟩
        · simp
      | cons => simp
  · rintro ⟨le,rfl⟩
    simp [Nat.mod_eq_of_lt (show d < 256 by omega),le]

theorem read : fields k bs = some x ↔ AssetNumber.Fits x.m ∧ x.kind = k ∧
    x.scale ≤ 28 ∧ (x.kind = .integer → x.scale = 0) ∧ bs = NumericFrame.body x := by
  simp only [fields,bind,Option.bind_eq_some_iff,Prod.exists,mantissa,suffix]
  constructor
  · rintro ⟨m,tail,⟨fit,h⟩,d,⟨small,tag,eq⟩,result⟩
    cases result
    exact ⟨fit,rfl,small,tag,by rw [h,eq]; rfl⟩
  · rintro ⟨fit,rfl,le,zero,rfl⟩
    exact ⟨_,_,⟨fit,rfl⟩,_,⟨le,zero,rfl⟩,rfl⟩

theorem exact : parse k bs = some x ↔ Valid x ∧ x.kind = k ∧ bs = NumericFrame.body x := by
  simp only [parse,bind,Option.bind_eq_some_iff,read]
  constructor
  · rintro ⟨q,⟨_,tag,_,_,bytes⟩,ok⟩
    split at ok
    · cases ok
      exact ⟨NumericCanonical.exact.mp (by assumption),tag,bytes⟩
    · contradiction
  · rintro ⟨ok,tag,bytes⟩
    exact ⟨x,⟨ok.1,tag,ok.2.1,ok.2.2.1,bytes⟩,ite_eq_left (NumericCanonical.exact.mpr ok)⟩

end SoraSwap.NumericBody
