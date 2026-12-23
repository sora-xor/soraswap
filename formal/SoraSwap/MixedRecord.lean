/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedRows
import SoraSwap.RecordProof

/-! Optional entry records for all supported parameter kinds. Outer failure is distinct from the absence of a record on a parameterless call. -/
namespace SoraSwap.MixedRecord

open IdSyntax (Profile)
open AssetABI (Param)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open NumericRecord (atoms Checked)
open EntrySchema (Small)
open MixedRows (assemble Parsed Allowed Aligned)

def build (p : Profile) (d : UInt16) (ps : List Param) (vs : Values) : Option (Option Bytes) :=
  (assemble p d vs).map fun ts =>
    if ps.isEmpty then none else some (EntryRecord.record (EntrySchema.hash ps) ts)

def project (p : Profile) (d : UInt16) (raw : Bytes) :=
  MixedRows.restore p d (EntryRecord.restore raw).2

def verify (p : Profile) (d : UInt16) (ps : List Param) (raw : Bytes) : Option Values := do
  let entries ← project p d raw
  let vs ← NumericRecord.restore ps entries
  if build p d ps vs = some (some raw) then some vs else none

structure Encoded (p : Profile) (d : UInt16) (ps : List Param) (vs : Values) (raw : Bytes) : Prop where
  present : ps ≠ []
  generated : build p d ps vs = some (some raw)
  schema : (EntryRecord.restore raw).1 = EntrySchema.hash ps
  bounded : raw.length ≤ 4659
  content : Aligned p d vs (EntryRecord.restore raw).2
  accepted : verify p d ps raw = some vs

variable {p : Profile} {d : UInt16} {ps : List Param} {vs ws : Values} {raw other : Bytes}

theorem rejected (ok : Parsed vs) : build p d ps vs = none ↔ ¬ Allowed p d vs := by
  rw [← MixedRows.exists_iff ok,build]
  cases assemble p d vs <;> simp

theorem absent (valid : Checked ps vs) : build p d ps vs = some none ↔ ps = [] := by
  constructor
  · intro no
    obtain ⟨ts,_,eq⟩ := Option.map_eq_some_iff.mp no
    cases ps with
    | nil => rfl
    | cons => simp at eq
  · intro empty
    rw [build,empty,MixedRows.assemble,(NumericCoverage.empty valid).mpr empty]
    rfl

theorem issued (ok : Parsed vs) (valid : Checked ps vs) (small : Small ps)
    (allowed : Allowed p d vs) (present : ps ≠ []) : ∃ raw, Encoded p d ps vs raw := by
  obtain ⟨ts,rows⟩ := (MixedRows.exists_iff ok).mpr allowed
  have aligned := MixedRows.aligned ok rows
  have count := valid.size
  rw [atoms,List.length_map] at count
  have room : EntryRecord.Room ts :=
    ⟨by rw [aligned.count,count]; exact small.1,aligned.size⟩
  let h := EntrySchema.hash ps
  let r := EntryRecord.record h ts
  have size : h.length = 32 := (EntrySchema.computed small).1
  have recovered : EntryRecord.restore r = (h,ts) := EntryRecord.recover room size
  have built : build p d ps vs = some (some r) := by simp [build,present,rows,r,h]
  have content : project p d r = some (atoms vs) := by
    rw [project,recovered]; exact aligned.read
  refine ⟨r,present,built,by rw [recovered],EntryRecord.maximum room size,
    by rw [recovered]; exact aligned,?_⟩
  simp only [verify,content,valid.roundtrip,Option.bind_eq_bind,Option.bind_some,built,↓reduceIte]

theorem exact (ok : Parsed vs) (valid : Checked ps vs) (small : Small ps) :
    build p d ps vs = some (some raw) ↔ Encoded p d ps vs raw := by
  refine ⟨fun built => ?_,Encoded.generated⟩
  have present : ps ≠ [] := by
    intro nil
    rw [(absent valid).mpr nil] at built
    cases built
  have allowed : Allowed p d vs := by
    obtain ⟨ts,got,_⟩ := Option.map_eq_some_iff.mp built
    exact (MixedRows.exists_iff ok).mp ⟨ts,got⟩
  obtain ⟨_,other⟩ := issued ok valid small allowed present
  cases Option.some.inj (Option.some.inj (other.generated.symm.trans built))
  exact other

theorem numeric (p : Profile) (d : UInt16) (r : RecordProof.Encoded ps vs raw) :
    build p d ps vs = some (some raw) := by
  have h := r.generated
  rw [RecordData.output,ite_eq_right (by simp [r.present])] at h
  obtain ⟨ts,got,rfl⟩ := Option.map_eq_some_iff.mp h
  simp [build,MixedRows.numeric p d got,r.present]

theorem submitted (yes : verify p d ps raw = some vs) :
    build p d ps vs = some (some raw) := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp yes
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
  split at eq
  · cases eq; assumption
  · contradiction

theorem known (one : Encoded p d ps vs raw) :
    verify p d ps other = some vs ↔ other = raw := by
  constructor
  · intro yes
    exact Option.some.inj (Option.some.inj ((submitted yes).symm.trans one.generated))
  · rintro rfl; exact one.accepted

theorem injective (one : Encoded p d ps vs raw) (two : Encoded p d ps ws other) :
    raw = other ↔ vs = ws := by
  constructor
  · rintro rfl
    exact Option.some.inj (one.accepted.symm.trans two.accepted)
  · rintro rfl
    exact Option.some.inj (Option.some.inj (one.generated.symm.trans two.generated))

end SoraSwap.MixedRecord
