/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Image

/-! Match every embedded C10 entry to its source plan in both directions.
The effective operation policy covers the whole declared import tree. -/
namespace SoraSwap.CodeC10Policy
open AssetAccess (Entry Plan Op)
open CodeC10Image (File Root text Certified Complete raw)
open CodeFlow (need within services)
open CodeC10Control (instruction)
open CodeC10Flow (Possible Run)
open CodePolicy (localWrite number source binary includes subset dispatch_iff reaches)
structure Loaded where
  file : File
  directory : List Root
  proof : Certified file directory

def inventory (files : List Loaded) :=
  files.flatMap fun x => x.directory.map fun r => (x.file,r)

variable {files : List Loaded} {bundle : List Entry} {e : Entry} {f : File} {r : Root}

theorem complete (hit : (f,r) ∈ inventory files) : Complete f r := by
  obtain ⟨x,_,row⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,mem,eq⟩ := List.mem_map.mp row
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact x.proof.all u mem

structure Match (f : File) (r : Root) (e : Entry) : Prop where
  named : e.name = f.owner ++ "." ++ r.method
  embedded : Complete f r
  writes : ∀ op, Possible (text f) (r.address / 4) (number op) ↔ localWrite op e.plan = true
  imports : Possible (text f) (r.address / 4) 0xa9 ↔ ∃ name, AssetAccess.Imported e.plan name
  execution : ∀ s, Run (text f) (r.address / 4) s →
    ∀ id, CodeC10Word.decode (raw f s.pc) = some (.syscall id) →
      id ∈ services ∧ id ∉ CodeDispatch.excluded ∧
      (∀ op, id = number op → AssetAccess.Reach e.plan op ∧ e.mutable = true ∧
        AssetAccess.admit e op = true ∧ (op ≠ .transfer →
          e.role = .assetOps ∧ e.name ∈ AssetAccess.issuers op)) ∧
      (id = 0xa9 → ∃ name, AssetAccess.Imported e.plan name)

theorem matchEntry (policy : AssetAccess.approved bundle = true) (mem : e ∈ bundle)
    (hit : (f,r) ∈ inventory files) (pair : source e = binary (f,r)) : Match f r e := by
  have ready := complete hit
  have matchesId := ready.paths
  simp only [source,binary,Prod.mk.injEq] at pair
  obtain ⟨name,transfer,mint,burn,register,via⟩ := pair
  have same : ∀ o, Possible (text f) (r.address / 4) (number o) ↔ localWrite o e.plan = true := by
    intro o
    rw [matchesId (number o) (by cases o <;> decide)]
    cases o <;> simp only [transfer,mint,burn,register,number]
  have ext : Possible (text f) (r.address / 4) 0xa9 ↔ ∃ target, AssetAccess.Imported e.plan target := by
    rw [matchesId 0xa9 (by decide),← dispatch_iff,via]
  refine ⟨name,ready,same,ext,?_⟩
  intro s run id host
  obtain ⟨x,_,row⟩ := List.mem_flatMap.mp hit
  obtain ⟨u,memU,eq⟩ := List.mem_map.mp row
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have allowed := ready.execution _ run
  obtain ⟨member,privateOK,_⟩ := CodeC10Image.restricted x.proof allowed.1 host
  rw [raw,← CodeImage.fetch_eq] at host
  have active := allowed.2.2 id (CodeC10Control.syscalls.mpr host)
  refine ⟨member,privateOK,?_,fun eq => ext.mp ((matchesId _ (by decide)).mpr (eq ▸ active))⟩
  intro o eq
  have path := reaches ((same o).mp ((matchesId _ (by cases o <;> decide)).mpr (eq ▸ active)))
  exact ⟨path, AssetAccess.mutating policy mem path,
    AssetAccess.approved_iff.mp policy e mem o path, AssetAccess.supply policy mem path⟩

structure Verified (files : List Loaded) (bundle : List Entry) : Prop where
  methods : ∀ f r, (f,r) ∈ inventory files → ∃ e ∈ bundle, Match f r e
  entries : ∀ e ∈ bundle, ∃ f r, (f,r) ∈ inventory files ∧ Match f r e

theorem verified (policy : AssetAccess.approved bundle = true) (fw bw : List Nat)
    (forward : includes ((inventory files).map binary) (bundle.map source) fw = true)
    (backward : includes (bundle.map source) ((inventory files).map binary) bw = true) :
    Verified files bundle := by
  constructor
  · intro file root hit
    obtain ⟨entry,mem,eq⟩ := List.mem_map.mp (subset forward (List.mem_map_of_mem hit))
    exact ⟨entry,mem,matchEntry policy mem hit eq⟩
  · intro entry mem
    obtain ⟨⟨file,root⟩,hit,eq⟩ := List.mem_map.mp (subset backward (List.mem_map_of_mem mem))
    exact ⟨file,root,hit,matchEntry policy mem hit eq.symm⟩

end SoraSwap.CodeC10Policy
