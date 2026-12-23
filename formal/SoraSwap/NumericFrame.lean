/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericScalar
import SoraSwap.PointerEnvelope

/-! Exact numeric bodies, schema-bound frames and pointer envelopes. Each inverse checks all bytes by re-encoding before accepting. -/
namespace SoraSwap.NumericFrame

open NumericScalar (Kind Scalar Valid)
open NoritoChecksum (Bytes little read field)

def tag : Kind → Nat
  | .quantity => 0x10
  | .integer => 0x11
  | .decimal => 0x12

def kind (t : Nat) :=
  if t = 0x10 then Kind.quantity else if t = 0x11 then Kind.integer else Kind.decimal

def schema : Kind → Bytes
  | .integer => [0x07,0xc0,0x39,0x45,0x73,0x63,0xb9,0xe1,0xd3,0x6b,0xbd,0x31,0xd9,0x3d,0xec,0x4a]
  | .decimal => [0xba,0x2f,0xfe,0xd5,0x2e,0x4d,0x8e,0xe1,0x6f,0x17,0xef,0xef,0xe1,0x82,0x85,0x24]
  | .quantity => [0xe4,0x76,0x99,0x84,0xc8,0x1c,0xe0,0xe8,0xb6,0x78,0xf2,0xeb,0x06,0x27,0x4e,0xe3]

def suffix (x : Scalar) : Bytes := if x.kind = .integer then [] else [x.scale.toUInt8]

def body (x : Scalar) :=
  let bs := Mantissa.encode x.m
  little 4 bs.length ++ (bs ++ suffix x)

def header (k : Kind) (bs : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ schema k ++ [0] ++ little 8 bs.length ++ field bs ++ [0]

def frame (x : Scalar) := header x.kind (body x) ++ body x
def envelope (x : Scalar) := PointerEnvelope.wrap (tag x.kind) (frame x)

def extract (k : Kind) (bs : Bytes) : Scalar :=
  let n := read (bs.take 4)
  let rest := bs.drop 4
  ⟨k,Mantissa.decode (rest.take n),((rest.drop n).headD 0).toNat⟩

def parseFrame (k : Kind) (bs : Bytes) : Option Scalar :=
  let x := extract k (bs.drop 40)
  if Valid x ∧ frame x = bs then some x else none

def parse (raw : Bytes) : Option Scalar := do
  let (t,bs) ← PointerEnvelope.parse raw
  let x ← parseFrame (kind t) bs
  if tag x.kind = t then some x else none

variable {k : Kind} {x y : Scalar} {bs raw : Bytes}

theorem selector (k : Kind) : kind (tag k) = k ∧ tag k < 256^2 ∧ (schema k).length = 16 := by
  cases k <;> decide

theorem header_size (k : Kind) (bs : Bytes) : (header k bs).length = 40 := by
  simp [header,(selector k).2.2,NoritoChecksum.length,NoritoChecksum.field_size]

theorem body_size (x : Scalar) : (body x).length =
    4 + (Mantissa.encode x.m).length + if x.kind = .integer then 0 else 1 := by
  simp only [body,List.length_append,NoritoChecksum.length,suffix,Nat.add_assoc]
  split <;> rfl

theorem frame_size (x : Scalar) : (frame x).length = 40 + (body x).length := by
  rw [frame,List.length_append,header_size]

theorem length (x : Scalar) : (envelope x).length = 79 + (body x).length := by
  rw [envelope,PointerEnvelope.length,frame_size,← Nat.add_assoc]

theorem bounds (ok : Valid x) :
    (body x).length ≤ 69 ∧ (frame x).length ≤ 109 ∧ (envelope x).length ≤ 148 ∧
    (x.kind = .integer → (envelope x).length ≤ 147) := by
  have h := Mantissa.length ok.1
  rw [length,frame_size,body_size]
  refine ⟨?_,?_,?_,?_⟩
  · split <;> omega
  · split <;> omega
  · split <;> omega
  · intro e; rw [ite_eq_left e]; omega

theorem fits (ok : Valid x) : PointerEnvelope.Fits (tag x.kind) (frame x) :=
  ⟨(selector x.kind).2.1,Nat.lt_of_le_of_lt (bounds ok).2.1 (by decide)⟩

theorem inverse (ok : Valid x) : extract x.kind (body x) = x := by
  have size : (Mantissa.encode x.m).length < 256^4 :=
    Nat.lt_of_le_of_lt (Mantissa.length ok.1) (by decide)
  have scale : ((suffix x).headD 0).toNat = x.scale := by
    unfold suffix
    split
    · exact (ok.2.2.1 (by assumption)).symm
    · have h := ok.2.1
      change x.scale.toUInt8.toNat = _
      exact Nat.mod_eq_of_lt (show x.scale < 256 by omega)
  simp only [extract,body,List.take_left' (NoritoChecksum.length 4 _),
    List.drop_left' (NoritoChecksum.length 4 _),NoritoChecksum.roundtrip size,
    List.take_left,List.drop_left,Mantissa.inverse,scale]

theorem exact_frame : parseFrame k bs = some x ↔ Valid x ∧ x.kind = k ∧ frame x = bs := by
  constructor
  · simp only [parseFrame]
    split
    · rename_i ok
      intro h
      cases h
      exact ⟨ok.1,rfl,ok.2⟩
    · simp
  · rintro ⟨ok,rfl,rfl⟩
    have cut : (frame x).drop 40 = body x := List.drop_left' (header_size ..)
    rw [parseFrame,cut,inverse ok]
    exact ite_eq_left ⟨ok,rfl⟩

theorem exact : parse raw = some x ↔ Valid x ∧ envelope x = raw := by
  simp only [parse,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨t,bs⟩,env,y,h,test⟩
    obtain ⟨ok,_,rfl⟩ := exact_frame.mp h
    split at test
    · rename_i eq
      cases test
      exact ⟨ok,by rw [envelope,eq]; exact (PointerEnvelope.exact.mp env).2⟩
    · contradiction
  · rintro ⟨ok,rfl⟩
    refine ⟨(tag x.kind,frame x),PointerEnvelope.exact.mpr ⟨fits ok,rfl⟩,x,?_,?_⟩
    · exact exact_frame.mpr ⟨ok,(selector x.kind).1.symm,rfl⟩
    · exact ite_eq_left rfl

theorem unique (a : Valid x) (b : Valid y) :
    envelope x = envelope y ↔ x = y := by
  constructor
  · intro eq
    exact Option.some.inj ((exact.mpr ⟨a,eq⟩).symm.trans (exact.mpr ⟨b,rfl⟩))
  · rintro rfl; rfl

end SoraSwap.NumericFrame
