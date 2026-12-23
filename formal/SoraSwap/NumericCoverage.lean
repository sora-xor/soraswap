/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericRecovery
import SoraSwap.AssetSignatures

/-! Classify the live writer parameters and identify records consisting entirely of checked numeric pointers. -/
namespace SoraSwap.NumericCoverage

open AssetABI (Signature Param)
open AssetSignatures (all)
open NumericRecord (Checked Packet atoms numeric)
open NumericFrame (envelope)
open AssetValues (Values)

def onlyNumbers (params : List Param) :=
  params.all fun p => (numeric p.kind).isSome

def counts (writers : List Signature) : List Nat :=
  let params := writers.flatMap Signature.params
  let nonempty := writers.filter fun s => !s.params.isEmpty
  [writers.length,nonempty.length,params.length,
    (nonempty.filter fun s => onlyNumbers s.params).length] ++
    [AssetABI.Kind.quantity,.integer,.decimal,.account,.asset,.domain,.name].map fun k =>
      (params.filter fun p => p.kind == k).length

theorem inventory : counts all = [87,84,196,31,68,55,3,7,7,1,55] := by decide +kernel

variable {params : List Param} {vs : Values}

theorem pointers (valid : Checked params vs) (numbers : onlyNumbers params = true) :
    ∀ (i : Nat) key v, vs[i]? = some (key,v) →
      ∃ k x, Packet vs i v k x ∧ (atoms vs)[i]? = some (.pointer (envelope x)) := by
  intro i key v hit
  have entry : (⟨key,v.kind⟩ : Param) ∈ params := by
    rw [← valid.ordered]
    exact List.mem_map.mpr ⟨_,List.mem_of_getElem? hit,rfl⟩
  have yes : (numeric v.kind).isSome = true := List.all_eq_true.mp numbers _ entry
  obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp yes
  obtain ⟨x,packet⟩ := valid.numericAt i key v hit _ h
  exact ⟨k,x,packet,packet.stored⟩

theorem empty (valid : Checked params vs) : atoms vs = [] ↔ params = [] := by
  rw [← List.length_eq_zero_iff,valid.size,List.length_eq_zero_iff]

end SoraSwap.NumericCoverage
