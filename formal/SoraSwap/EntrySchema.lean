/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CompactField
import SoraSwap.PayloadHash
import SoraSwap.ClientEcho
import SoraSwap.AssetSignatures

/-! EntrypointArgumentSchemaV1 for flat writer parameters. Hash material starts with the dedicated domain followed by the complete framed schema. -/
namespace SoraSwap.EntrySchema

open AssetABI (Param Kind)
open NoritoChecksum (Bytes little field)
open CompactField (vector pack)
open ClientEcho (utf8)

inductive Frame where
  | schema
  | record
  deriving DecidableEq

def identifier : Frame → Bytes
  | .schema => [0xc8,0x79,0x66,0xa4,0x10,0x3a,0xd5,0xd1,0xce,0x81,0xea,0xd2,0xde,0x65,0xb1,0xed]
  | .record => [0x87,0xea,0xbd,0x05,0xa0,0xda,0xe4,0x71,0x9e,0x42,0x1c,0xa8,0x15,0xf3,0x44,0x49]

def header (f : Frame) (bs : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ identifier f ++ [0] ++ little 8 bs.length ++ field bs ++ [2]

def frame (f : Frame) (bs : Bytes) := header f bs ++ bs

def code : Kind → Nat
  | .integer => 0
  | .decimal => 1
  | .quantity => 2
  | .name => 6
  | .account => 7
  | .asset => 8
  | .domain => 10

def node (k : Nat) := little 4 5 ++ pack (little 4 k)

def leaf (key : String) (k : Nat) := pack (pack (utf8 key)) ++ pack (pack (vector [node k]))

def entry (p : Param) := leaf p.key (code p.kind)
def encode (ps : List Param) := frame .schema (pack (vector (ps.map entry)))

def domain := utf8 "KOTODAMA_ENTRYPOINT_ARGUMENT_SCHEMA_V1" ++ [0]
def material (ps : List Param) := domain ++ encode ps
def hash (ps : List Param) := PayloadHash.signing (material ps)

def Small (ps : List Param) := ps.length ≤ 13 ∧ ∀ p ∈ ps, (utf8 p.key).length ≤ 25

variable {ps qs : List Param} {p q : Param} {xs ys : Bytes}

theorem header_size (f : Frame) (bs : Bytes) : (header f bs).length = 40 := by
  have len : (identifier f).length = 16 := by cases f <;> rfl
  simp [header,len,NoritoChecksum.length,NoritoChecksum.field_size]

theorem length (f : Frame) (bs : Bytes) : (frame f bs).length = 40 + bs.length := by
  rw [frame,List.length_append,header_size]

theorem drop (f : Frame) (bs : Bytes) : (frame f bs).drop 40 = bs :=
  List.drop_left' (header_size ..)

theorem fixed {f : Frame} (eq : frame f xs = frame f ys) : xs = ys := by
  rw [← drop f xs,eq,drop]

theorem live : ∀ s ∈ AssetSignatures.all, Small s.params := by
  have h : AssetSignatures.all.all (fun s => decide (s.params.length ≤ 13) &&
      s.params.all fun a => decide ((utf8 a.key).length ≤ 25)) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,Small] using h

theorem small_pack {bs : Bytes} (short : bs.length < 128) : (pack bs).length = 1 + bs.length := by
  rw [pack,List.length_append,CompactField.size,ite_eq_left short]

theorem entry_size (h : (utf8 p.key).length ≤ 25) : (entry p).length ≤ 47 := by
  have tail (k : Kind) : (pack (pack (vector [node (code k)]))).length = 20 := by
    cases k <;> decide
  have once := small_pack (bs := utf8 p.key) (by omega)
  have twice := small_pack (bs := pack (utf8 p.key)) (by omega)
  rw [entry,leaf,List.length_append,tail,twice,once]
  omega

theorem sizes (h : Small ps) :
    CompactField.Fits (ps.map entry) ∧ (vector (ps.map entry)).length ≤ 645 ∧
    (encode ps).length ≤ 687 ∧ (material ps).length < 2^128 := by
  have count : (ps.map entry).length ≤ 13 := by rw [List.length_map]; exact h.1
  have fieldBound : ∀ a ∈ ps.map entry, a.length ≤ 47 := by
    intro a mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact entry_size (h.2 b hb)
  have size := CompactField.total fieldBound
  have len := CompactField.short (vector (ps.map entry))
  have head : domain.length ≤ 64 := by decide
  refine ⟨⟨by omega,fun a h => Nat.lt_of_le_of_lt (fieldBound a h) (by decide)⟩,by omega,?_⟩
  rw [material,List.length_append,encode,length]
  omega

theorem computed (h : Small ps) :
    (hash ps).length = 32 ∧ ∃ digest, PayloadHash.Conforms (material ps) digest ∧
      hash ps = DetachedSigning.Projection.mark digest :=
  ⟨PayloadHash.signing_length _,_,(PayloadHash.exact ..).mpr ⟨(sizes h).2.2.2,rfl⟩,rfl⟩

end SoraSwap.EntrySchema
