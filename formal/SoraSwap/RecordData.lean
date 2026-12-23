/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EntryRecord
import SoraSwap.NumericCoverage

/-! Assemble pointer-only records. Opaque identifiers, missing atoms and absent parameter records are outside this serialization branch. -/
namespace SoraSwap.RecordData

open NoritoChecksum (Bytes)
open AssetABI (Param)
open AssetValues (Values)
open NumericRecord (Atom atoms Checked)
open NumericCoverage (onlyNumbers)

def collect : List Atom → Option (List Bytes)
  | [] => some []
  | .pointer t :: rest => (collect rest).map (t :: ·)
  | _ => none

def output (params : List Param) (vs : Values) : Option Bytes :=
  if params.isEmpty then none else
    (collect (atoms vs)).map (EntryRecord.record (EntrySchema.hash params))

variable {xs : List Atom} {ts : List Bytes} {params : List Param} {vs : Values}

theorem collect_iff : collect xs = some ts ↔ xs = ts.map Atom.pointer := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp [collect]
  | cons a xs ih =>
    cases a with
    | pointer t =>
      cases ts <;> simp [collect,Option.map_eq_some_iff,ih]
      exact and_comm
    | literal => cases ts <;> simp [collect]
    | missing => cases ts <;> simp [collect]

theorem complete (all : ∀ a ∈ xs, ∃ bs, a = .pointer bs ∧ bs.length ≤ 148) :
    ∃ ts, collect xs = some ts ∧ ∀ b ∈ ts, b.length ≤ 148 := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a xs ih =>
    obtain ⟨bs,rfl,len⟩ := all _ List.mem_cons_self
    obtain ⟨ts,rest,small⟩ := ih (fun x h => all _ (List.mem_cons_of_mem _ h))
    refine ⟨bs::ts,by rw [collect,rest]; rfl,?_⟩
    intro t h
    rcases List.mem_cons.mp h with rfl | mem
    · exact len
    · exact small _ mem

theorem assembled (valid : Checked params vs) (numeric : onlyNumbers params = true)
    (arity : params.length ≤ 8) : ∃ ts, collect (atoms vs) = some ts ∧ EntryRecord.Fits ts := by
  have all : ∀ a ∈ atoms vs, ∃ bs, a = .pointer bs ∧ bs.length ≤ 148 := by
    intro a mem
    obtain ⟨⟨key,v⟩,entry,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp entry
    obtain ⟨k,x,packet,stored⟩ := NumericCoverage.pointers valid numeric _ _ _ pos
    rw [atoms,List.getElem?_map,pos,Option.map_some] at stored
    exact ⟨_,Option.some.inj stored,packet.size⟩
  obtain ⟨tlvs,eq,small⟩ := complete all
  have size := valid.size
  rw [collect_iff.mp eq,List.length_map] at size
  exact ⟨tlvs,eq,size ▸ arity,small⟩

theorem live :
    ∀ s ∈ AssetSignatures.all, onlyNumbers s.params = true → s.params.length ≤ 8 := by
  have h : AssetSignatures.all.all (fun s =>
      decide (onlyNumbers s.params = true → s.params.length ≤ 8)) = true := by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

end SoraSwap.RecordData
