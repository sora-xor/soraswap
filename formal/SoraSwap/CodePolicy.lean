/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeImage
import SoraSwap.AssetAccess

/-!
Match the exact local write kinds and the presence of contract dispatch
at each embedded entrypoint. An imported plan is checked in the child's
image. A dispatch instruction alone cannot identify a runtime target.
-/
namespace SoraSwap.CodePolicy
open AssetAccess (Entry Plan Op)
open CodeImage (File Root Certified text Complete)
open CodeFlow (Possible within need instruction Run services)

structure Loaded where
  file : File
  directory : List Root
  proof : Certified file directory

def inventory (files : List Loaded) :=
  files.flatMap fun x => x.directory.map fun r => (x.file,r)

def localWrite (op : Op) : Plan → Bool
  | .none | .via .. => false
  | .write a => decide (a = op)
  | .both l r => localWrite op l || localWrite op r

def dispatch : Plan → Bool
  | .via .. => true
  | .both l r => dispatch l || dispatch r
  | _ => false

def number : Op → Nat
  | .transfer => 0x2c
  | .mint => 0x22
  | .burn => 0x23
  | .register => 0x20

abbrev Summary := String × Bool × Bool × Bool × Bool × Bool

def source (e : Entry) : Summary :=
  (e.name, localWrite .transfer e.plan, localWrite .mint e.plan, localWrite .burn e.plan,
    localWrite .register e.plan, dispatch e.plan)

def binary (x : File × Root) : Summary :=
  let hit := fun id => within (need id) x.2.mask
  (x.1.owner ++ "." ++ x.2.method, hit 0x2c, hit 0x22, hit 0x23, hit 0x20, hit 0xa9)

def includes (xs ys : List Summary) (indices : List Nat) :=
  xs.map some == indices.map (ys[·]?)

variable {op : Op} {p : Plan} {xs ys : List Summary} {indices : List Nat}
  {files : List Loaded} {bundle : List Entry} {e : Entry} {f : File} {r : Root}

theorem subset (ok : includes xs ys indices = true) : xs ⊆ ys := by
  intro x mem
  have present := List.mem_map_of_mem (f := some) mem
  rw [eq_of_beq ok] at present
  obtain ⟨_,_,same⟩ := List.mem_map.mp present
  exact List.mem_of_getElem? same

theorem reaches (w : localWrite op p = true) : AssetAccess.Reach p op := by
  induction p with
  | none | via => contradiction
  | write a =>
    simp [localWrite] at w
    subst a
    exact .here _
  | both a b l r =>
    rw [localWrite,Bool.or_eq_true] at w
    exact w.elim (fun h => .left (l h)) (fun h => .right (r h))

theorem dispatch_iff : dispatch p = true ↔ ∃ name, AssetAccess.Imported p name := by
  simp only [← AssetAccess.Plan.imports_iff]
  induction p with
  | none | write => simp [dispatch,AssetAccess.Plan.imports]
  | via => simp [dispatch,AssetAccess.Plan.imports]
  | both a b l r =>
    simp only [dispatch,Bool.or_eq_true,l,r,AssetAccess.Plan.imports,List.mem_append,exists_or]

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
    ∀ id, instruction (text f) s.pc = .host id →
      id ∈ services ∧
      (∀ op, id = number op → AssetAccess.Reach e.plan op ∧ e.mutable = true ∧
        AssetAccess.admit e op = true ∧ (op ≠ .transfer →
          e.role = .assetOps ∧ e.name ∈ AssetAccess.issuers op)) ∧
      (id = 0xa9 → ∃ name, AssetAccess.Imported e.plan name)

theorem matchEntry (policy : AssetAccess.approved bundle = true) (mem : e ∈ bundle)
    (hit : (f,r) ∈ inventory files) (pair : source e = binary (f,r)) : Match f r e := by
  have ready := complete hit
  have matchesId := ready.2.2.2.1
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
  have seen : Possible (text f) (r.address / 4) id := ⟨_,(CodeFlow.stack run).1,host⟩
  refine ⟨(ready.2.2.2.2 s run).2.2 id host |>.1,?_,fun eq => ext.mp (eq ▸ seen)⟩
  intro o eq
  have path := reaches ((same o).mp (eq ▸ seen))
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

end SoraSwap.CodePolicy
