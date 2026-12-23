/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RecordData

/-! Decode fully numeric arguments from the outer frame at the same ABI. Reconstructed bytes must match the entire candidate, including its header and hash. -/
namespace SoraSwap.RecordProof

open AssetABI (Signature Param)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open NumericRecord (Atom atoms Checked)
open NumericCoverage (onlyNumbers)
open EntrySchema (Small)
open RecordData (collect output)

def project (raw : Bytes) := (EntryRecord.restore raw).2.map Atom.pointer

def verify (params : List Param) (raw : Bytes) : Option Values := do
  let vs ← NumericRecord.restore params (project raw)
  if output params vs = some raw then some vs else none

structure Encoded (params : List Param) (vs : Values) (raw : Bytes) : Prop where
  present : params ≠ []
  small : Small params
  numbers : onlyNumbers params = true
  generated : output params vs = some raw
  schema : (EntryRecord.restore raw).1 = EntrySchema.hash params
  bounded : raw.length ≤ 1395
  content : project raw = atoms vs
  accepted : verify params raw = some vs

variable {params : List Param} {vs ws : Values} {raw other : Bytes} {s : Signature}

theorem issued (valid : Checked params vs) (small : Small params) (arity : params.length ≤ 8)
    (only : onlyNumbers params = true) (nonempty : params ≠ []) :
    ∃ raw, Encoded params vs raw := by
  obtain ⟨ts,someTs,fit⟩ := RecordData.assembled valid only arity
  let h := EntrySchema.hash params
  let r := EntryRecord.record h ts
  have size : h.length = 32 := (EntrySchema.computed small).1
  have recovered : EntryRecord.restore r = (h,ts) := EntryRecord.exact fit size
  have built : output params vs = some r := by simp [output,nonempty,someTs,r,h]
  have content : project r = atoms vs := by
    rw [project,recovered,RecordData.collect_iff.mp someTs]
  refine ⟨r,nonempty,small,only,built,by rw [recovered],EntryRecord.limit fit size,content,?_⟩
  simp only [verify,content,valid.roundtrip,Option.bind_eq_bind,Option.bind_some,built,↓reduceIte]

theorem exact (valid : Checked s.params vs) (declared : s ∈ AssetSignatures.all)
    (numbers : onlyNumbers s.params = true) :
    output s.params vs = some raw ↔ Encoded s.params vs raw := by
  refine ⟨fun built => ?_,Encoded.generated⟩
  have present : s.params ≠ [] := by intro h; simp [output,h] at built
  obtain ⟨other,ok⟩ := issued valid (EntrySchema.live _ declared) (RecordData.live _ declared numbers)
    numbers present
  cases Option.some.inj (ok.generated.symm.trans built)
  exact ok

theorem absent (valid : Checked s.params vs) (declared : s ∈ AssetSignatures.all)
    (numbers : onlyNumbers s.params = true) : output s.params vs = none ↔ s.params = [] := by
  constructor
  · intro no
    by_cases empty : s.params = []
    · exact empty
    obtain ⟨r,ok⟩ := issued valid (EntrySchema.live _ declared) (RecordData.live _ declared numbers)
      numbers empty
    rw [ok.generated] at no
    contradiction
  · intro empty; simp [output,empty]

theorem submitted (yes : verify params raw = some vs) : output params vs = some raw := by
  obtain ⟨ws,_,ok⟩ := Option.bind_eq_some_iff.mp yes
  split at ok
  · cases ok; assumption
  · contradiction

theorem known (one : Encoded params vs raw) :
    verify params other = some vs ↔ other = raw := by
  constructor
  · intro yes
    exact Option.some.inj ((submitted yes).symm.trans one.generated)
  · rintro rfl; exact one.accepted

theorem injective (one : Encoded params vs raw) (two : Encoded params ws other) :
    raw = other ↔ vs = ws := by
  constructor
  · rintro rfl
    exact Option.some.inj (one.accepted.symm.trans two.accepted)
  · rintro rfl
    exact Option.some.inj (one.generated.symm.trans two.generated)

end SoraSwap.RecordProof
