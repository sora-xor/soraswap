/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.IdentifierBody
import SoraSwap.PointerEnvelope

/-! Full identifier pointer frames. The type tag, nominal schema, flag, payload, checksum and marked hash must all agree on re-encoding. -/
namespace SoraSwap.IdentifierFrame

open IdSyntax (Profile)
open Identifier (Kind Id Valid kind)
open NoritoChecksum (Bytes little field)
open IdentifierBody (body extract)

def tag : Kind → Nat
  | .account => 1
  | .asset => 2
  | .name => 3
  | .domain => 8

def select (t : Nat) : Kind :=
  if t = 1 then .account else if t = 2 then .asset else if t = 3 then .name else .domain

def schema : Kind → Bytes
  | .name => [0xb7,0x3a,0x6b,0xf4,0xd2,0x9e,0x5b,0x67,0xbc,0x73,0x60,0xd7,0xdc,0x5e,0xa5,0xb9]
  | .domain => [0x04,0x4c,0x22,0x5b,0x83,0xd0,0x13,0xda,0x67,0xe9,0x85,0x80,0x9c,0x84,0xab,0xcc]
  | .asset => [0x84,0x4f,0x4a,0xcd,0x5a,0x7d,0x4f,0x30,0x09,0xaa,0x58,0x8b,0xa0,0x8a,0x32,0x0f]
  | .account => [0x60,0xe8,0x14,0x73,0xae,0xd0,0xa1,0x27,0x6f,0x1c,0x57,0x76,0xd0,0xf6,0x9c,0x38]

def flags (k : Kind) : UInt8 := if k = .account then 0 else 2

def header (k : Kind) (bs : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ schema k ++ [0] ++ little 8 bs.length ++ field bs ++ [flags k]

def frame (x : Id) := header (kind x) (body x) ++ body x
def envelope (x : Id) := PointerEnvelope.wrap (tag (kind x)) (frame x)

def parse (p : Profile) (raw : Bytes) : Option Id := do
  let pair ← PointerEnvelope.parse raw
  let x ← extract (pair.2.drop 40) (select pair.1)
  if Valid p x ∧ envelope x = raw then some x else none

variable {x y : Id} {p : Profile} {bs raw : Bytes}

theorem selector (k : Kind) : select (tag k) = k ∧ tag k < 256^2 ∧ (schema k).length = 16 := by
  cases k <;> decide

theorem header_size (k : Kind) (bs : Bytes) : (header k bs).length = 40 := by
  simp [header,(selector k).2.2,NoritoChecksum.length,NoritoChecksum.field_size]

theorem length (x : Id) : (frame x).length = 40 + (body x).length ∧
    (envelope x).length = 79 + (body x).length := by
  rw [envelope,PointerEnvelope.length,frame,List.length_append,header_size,← Nat.add_assoc]
  exact ⟨rfl,rfl⟩

theorem bounds (ok : Valid p x) :
    (body x).length ≤ 257 ∧ (frame x).length ≤ 297 ∧ (envelope x).length ≤ 336 := by
  have h := IdentifierBody.bounds ok
  rw [(length x).1,(length x).2]
  omega

theorem fits (ok : Valid p x) : PointerEnvelope.Fits (tag (kind x)) (frame x) :=
  ⟨(selector _).2.1,Nat.lt_of_le_of_lt (bounds ok).2.1 (by decide)⟩

theorem checked (ok : Valid p x) :
    PointerEnvelope.parse (envelope x) = some (tag (kind x),frame x) :=
  PointerEnvelope.exact.mpr ⟨fits ok,rfl⟩

theorem exact : parse p raw = some x ↔ Valid p x ∧ envelope x = raw := by
  constructor
  · intro yes
    obtain ⟨pair,_,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨y,_,test⟩ := Option.bind_eq_some_iff.mp rest
    split at test
    · cases test; assumption
    · contradiction
  · rintro ⟨ok,rfl⟩
    have cut : (frame x).drop 40 = body x := List.drop_left' (header_size ..)
    simp only [parse,checked ok,Option.bind_eq_bind,Option.bind_some,cut,
      (selector _).1,IdentifierBody.recovered ok,ok,and_self,↓reduceIte]

theorem injective (a : Valid p x) (b : Valid p y) : envelope x = envelope y ↔ x = y := by
  constructor
  · intro eq
    exact Option.some.inj ((exact.mpr ⟨a,eq⟩).symm.trans (exact.mpr ⟨b,rfl⟩))
  · rintro rfl; rfl

theorem hash (ok : Valid p x) :
    ∃ digest, PayloadHash.Conforms (frame x) digest ∧
      envelope x = PointerEnvelope.header (tag (kind x)) (frame x).length ++
        (frame x ++ DetachedSigning.Projection.mark digest) :=
  (PointerEnvelope.checked (checked ok)).2.2

end SoraSwap.IdentifierFrame
