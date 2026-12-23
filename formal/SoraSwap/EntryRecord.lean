/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SchemaOrder

/-! Compact record framing and lossless recovery of every pointer occurrence. Hash comparisons remain separate from record injectivity. -/
namespace SoraSwap.EntryRecord

open NoritoChecksum (Bytes little)
open CompactField (vector pack split unpack)
open EntrySchema (frame)

def pointer (tlv : Bytes) := little 4 2 ++ pack (little 8 tlv.length ++ tlv)

def encode (digest : Bytes) (values : List Bytes) :=
  frame .record (pack digest ++ pack (vector values))

def read (raw : Bytes) :=
  let pair := split (raw.drop 40)
  (pair.1,unpack (split pair.2).1)

def unwrap (raw : Bytes) := (split (raw.drop 4)).1.drop 8

def Fits (tlvs : List Bytes) := tlvs.length ≤ 8 ∧ ∀ t ∈ tlvs, t.length ≤ 148

/-- Room for every signature, including nested strings and the larger name envelopes. -/
def Room (tlvs : List Bytes) := tlvs.length ≤ 13 ∧ ∀ t ∈ tlvs, t.length ≤ 336

variable {h g tlv : Bytes} {ts us : List Bytes}

theorem size (tlv : Bytes) : (pointer tlv).length ≤ 14 + tlv.length := by
  have h := CompactField.short (little 8 tlv.length ++ tlv)
  rw [List.length_append,NoritoChecksum.length] at h
  rw [pointer,List.length_append,NoritoChecksum.length]
  omega

theorem inverse (ok : tlv.length ≤ 336) : unwrap (pointer tlv) = tlv := by
  have len : (little 8 tlv.length ++ tlv).length < 16384 := by
    rw [List.length_append,NoritoChecksum.length]; omega
  rw [unwrap,pointer,List.drop_left' (NoritoChecksum.length ..)]
  have take := CompactField.separated len []
  rw [List.append_nil] at take
  rw [take]
  exact List.drop_left' (NoritoChecksum.length ..)

theorem bound (ok : Fits ts) :
    CompactField.Fits (ts.map pointer) ∧ (vector (ts.map pointer)).length ≤ 1320 := by
  have len : (ts.map pointer).length ≤ 8 := by rw [List.length_map]; exact ok.1
  have small : ∀ row ∈ ts.map pointer, row.length ≤ 162 := by
    intro row seen
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp seen
    have h := size t
    have b := ok.2 _ mem
    omega
  have b := CompactField.total small
  exact ⟨⟨by omega,fun a h => Nat.lt_of_le_of_lt (small a h) (by decide)⟩,by omega⟩

theorem capacity (ok : Room ts) :
    CompactField.Fits (ts.map pointer) ∧ (vector (ts.map pointer)).length ≤ 4584 := by
  have len : (ts.map pointer).length ≤ 13 := by rw [List.length_map]; exact ok.1
  have small : ∀ row ∈ ts.map pointer, row.length ≤ 350 := by
    intro row seen
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp seen
    have h := size t
    have b := ok.2 _ mem
    omega
  have b := CompactField.total small
  exact ⟨⟨by omega,fun a h => Nat.lt_of_le_of_lt (small a h) (by decide)⟩,by omega⟩

def record (digest : Bytes) (tlvs : List Bytes) := encode digest (tlvs.map pointer)

def restore (raw : Bytes) := ((read raw).1,(read raw).2.map unwrap)

theorem limit (ok : Fits ts) (len : h.length = 32) :
    (record h ts).length ≤ 1395 := by
  have b := (bound ok).2
  have small := CompactField.short (vector (ts.map pointer))
  rw [record,encode,EntrySchema.length,List.length_append,EntrySchema.small_pack (by omega)]
  omega

theorem maximum (ok : Room ts) (len : h.length = 32) :
    (record h ts).length ≤ 4659 := by
  have b := (capacity ok).2
  have small := CompactField.short (vector (ts.map pointer))
  rw [record,encode,EntrySchema.length,List.length_append,EntrySchema.small_pack (by omega)]
  omega

theorem recover (ok : Room ts) (len : h.length = 32) :
    restore (record h ts) = (h,ts) := by
  have first := CompactField.separated (xs := h) (by omega) (pack (vector (ts.map pointer)))
  have second := CompactField.separated (Nat.lt_of_le_of_lt (capacity ok).2 (by decide)) []
  rw [List.append_nil] at second
  simp only [restore,read,record,encode,EntrySchema.drop,first,second,
    CompactField.restored (capacity ok).1,List.map_map]
  have change : ∀ a ∈ ts, (unwrap ∘ pointer) a = id a := by
    intro a member
    simp only [Function.comp_apply,id_eq,inverse (ok.2 a member)]
  have eq := List.map_congr_left change
  rw [eq,List.map_id]

theorem exact (ok : Fits ts) (len : h.length = 32) :
    restore (record h ts) = (h,ts) :=
  recover ⟨Nat.le_trans ok.1 (by decide),fun a h => Nat.le_trans (ok.2 a h) (by decide)⟩ len

theorem same (left : Fits ts) (right : Fits us) (lh : h.length = 32) (lg : g.length = 32) :
    record h ts = record g us ↔ h = g ∧ ts = us := by
  constructor
  · intro eq
    have got := congrArg restore eq
    rw [exact left lh,exact right lg] at got
    exact Prod.mk.inj got
  · rintro ⟨rfl,rfl⟩; rfl

end SoraSwap.EntryRecord
