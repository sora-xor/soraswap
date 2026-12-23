/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IdentifierFrame
import SoraSwap.NumericRecord

/-! Complete each identifier position in a checked record. A successful projection restores the original typed value, including the literal spelling on the selected chain. -/
namespace SoraSwap.MixedAtom

open IdSyntax (Profile)
open Identifier (Id Kind)
open NumericRecord (Atom atom numeric)
open NoritoChecksum (Bytes)
open AssetValues (Value)

def identifier : AssetABI.Kind → Option Kind
  | .account => some .account
  | .asset => some .asset
  | .domain => some .domain
  | .name => some .name
  | _ => none

def encode (p : Profile) (d : UInt16) : Atom → Option Bytes
  | .pointer raw => some raw
  | .literal v => do
    let k ← identifier v.kind
    let x ← Identifier.read p d k v.text
    return IdentifierFrame.envelope x
  | .missing => none

def restore (p : Profile) (d : UInt16) (raw : Bytes) : Option Atom :=
  if (PointerEnvelope.extract raw).1 < 16 then
    (IdentifierFrame.parse p raw).map fun x => .literal (Identifier.value d x)
  else some (.pointer raw)

def Allowed (p : Profile) (d : UInt16) (v : Value) :=
  ∀ k, identifier v.kind = some k →
    ∃ x, Identifier.Valid p x ∧ Identifier.kind x = k ∧ Identifier.value d x = v

structure Verified (p : Profile) (d : UInt16) (v : Value) (raw : Bytes) : Prop where
  stored : encode p d (atom v) = some raw
  read : restore p d raw = some (atom v)
  bound : raw.length ≤ 336
  literal : ∀ k, identifier v.kind = some k →
    ∃ x, Identifier.Valid p x ∧ Identifier.kind x = k ∧ Identifier.text d x = v.text ∧
      Identifier.value d x = v ∧ IdentifierFrame.envelope x = raw ∧
      IdentifierFrame.parse p raw = some x
  scalar : ∀ k, numeric v.kind = some k →
    ∃ x, NumericScalar.Valid x ∧ x.kind = k ∧ NumericScalar.value x = v ∧
      NumericFrame.envelope x = raw ∧ NumericFrame.parse raw = some x

variable {p : Profile} {d : UInt16} {v : Value} {k : Kind} {raw : Bytes}

theorem type_iff : identifier v.kind = some k ↔ v.kind = k.abi := by
  cases v <;> cases k <;> simp [Value.kind,identifier,Kind.abi]

theorem alternate : numeric v.kind = none ↔ ∃ k, identifier v.kind = some k := by
  cases v <;> simp [Value.kind,numeric,identifier]

theorem restored {x : Id} (valid : Identifier.Valid p x) (d : UInt16) :
    restore p d (IdentifierFrame.envelope x) = some (.literal (Identifier.value d x)) := by
  have tag (k : Kind) : IdentifierFrame.tag k < 16 := by cases k <;> decide
  have sel := (IdentifierFrame.selector (Identifier.kind x)).2.1
  rw [restore,IdentifierFrame.envelope,PointerEnvelope.recovered sel]
  change (if IdentifierFrame.tag (Identifier.kind x) < 16 then
    (IdentifierFrame.parse p (IdentifierFrame.envelope x)).map _ else _) = _
  rw [ite_eq_left (tag (Identifier.kind x)),IdentifierFrame.exact.mpr ⟨valid,rfl⟩,Option.map_some]

theorem number {x : NumericScalar.Scalar} (p : Profile) (d : UInt16) :
    restore p d (NumericFrame.envelope x) = some (.pointer (NumericFrame.envelope x)) := by
  have tag (k : NumericScalar.Kind) : ¬ NumericFrame.tag k < 16 := by cases k <;> decide
  rw [restore,NumericFrame.envelope,PointerEnvelope.recovered (NumericFrame.selector _).2.1]
  exact ite_eq_right (tag x.kind)

theorem identity (h : identifier v.kind = some k) {x : Id}
    (kind : Identifier.kind x = k) (text : Identifier.text d x = v.text) :
    Identifier.value d x = v := by
  have typed := type_iff.mp h
  rw [← kind] at typed
  cases v <;> cases x <;> simp [Value.kind,Identifier.kind,Kind.abi] at typed
    <;> exact congrArg _ text

theorem exact (ok : AssetValues.parse v.text v.kind = some v) :
    encode p d (atom v) = some raw ↔ Verified p d v raw := by
  refine ⟨fun yes => ?_,Verified.stored⟩
  cases num : numeric v.kind with
  | some scalar =>
    obtain ⟨x,valid,typed,value,entry⟩ := NumericRecord.assigned ok num
    have copy := yes
    rw [entry,encode] at copy
    cases Option.some.inj copy
    refine ⟨yes,by rw [entry]; exact number ..,
      Nat.le_trans (NumericFrame.bounds valid).2.2.1 (by decide),?_,?_⟩
    · intro t h
      have no := alternate.mpr ⟨_,h⟩
      rw [num] at no
      contradiction
    · intro t h
      cases Option.some.inj (num.symm.trans h)
      exact ⟨x,valid,typed,value,rfl,NumericFrame.exact.mpr ⟨valid,rfl⟩⟩
  | none =>
    have entry : atom v = .literal v := by simp only [atom,num]
    have copy := yes
    rw [entry,encode] at copy
    obtain ⟨k,h,rest⟩ := Option.bind_eq_some_iff.mp copy
    obtain ⟨x,got,eq⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨valid,kind,text⟩ := Identifier.exact.mp got
    have value := identity h kind text
    cases eq
    refine ⟨yes,by rw [entry,restored valid,value],(IdentifierFrame.bounds valid).2.2,?_,?_⟩
    · intro t ht
      cases Option.some.inj (h.symm.trans ht)
      exact ⟨x,valid,kind,text,value,rfl,IdentifierFrame.exact.mpr ⟨valid,rfl⟩⟩
    · intro t ht; rw [num] at ht; contradiction

theorem admitted (ok : AssetValues.parse v.text v.kind = some v) :
    (∃ raw, encode p d (atom v) = some raw) ↔ Allowed p d v := by
  constructor
  · rintro ⟨raw,yes⟩ k h
    obtain ⟨x,valid,typed,_,value,_⟩ := ((exact ok).mp yes).literal k h
    exact ⟨x,valid,typed,value⟩
  · intro allow
    cases num : numeric v.kind with
    | some k =>
      obtain ⟨x,_,_,_,entry⟩ := NumericRecord.assigned ok num
      exact ⟨_,by rw [entry,encode]⟩
    | none =>
      obtain ⟨k,h⟩ := alternate.mp num
      obtain ⟨x,valid,typed,value⟩ := allow k h
      have txt := (Identifier.types d x).2
      rw [value] at txt
      have got := Identifier.exact.mpr ⟨valid,typed,txt.symm⟩
      exact ⟨_,by simp only [atom,num,encode,h,Option.bind_eq_bind,Option.bind_some,got]; rfl⟩

end SoraSwap.MixedAtom
