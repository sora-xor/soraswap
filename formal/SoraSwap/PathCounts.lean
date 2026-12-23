/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathInventory
import SoraSwap.PathSpectrum
import SoraSwap.AssetRuleIdentity
import SoraSwap.AssetPathComplete

/-!
A reviewed count policy for all public roots. Omitted entries in the
inventory are required to have exactly the empty successful word.
Combine this with the order rules for registration, mint and burn.
-/
namespace SoraSwap.PathCounts
open AssetAccess (Entry Op)
open AssetPath (Rule Site Runs Certified Shape policy)
open AssetRuleIdentity (Unique name)
open PathIntervals (Ranges Has point)
open PathSpectrum (sizes)
open PathInventory (writers)

def inventory (table : List Rule) :=
  (table.map fun r => (name r, sizes r.body)).filter fun p => p.2 != point 0

def expected (root : String) := (writers.lookup root).getD (point 0)

def permits (root : String) (ops : List Op) :=
  let width := (expected root).any fun a => decide (a.1 ≤ ops.length ∧ ops.length ≤ a.2)
  width && match policy root with
    | some choices => choices.contains ops
    | none => ops.all (· == .transfer)

structure Checked (entries : List Entry) (table : List Rule) : Prop where
  routes : Certified entries table
  unique : Unique table
  counts : inventory table = writers

variable {entries : List Entry} {table : List Rule} {r : Rule}
  {root : String} {ops : List Op} {n : Nat}

theorem permits_iff :
    permits root ops = true ↔ Has (expected root) ops.length ∧ Shape root ops := by
  unfold permits Shape
  cases policy root <;>
    simp [Has,List.any_eq_true,List.all_eq_true]

theorem Checked.row (c : Checked entries table) (mem : r ∈ table) :
    expected r.entry.name = sizes r.body := by
  unfold expected
  rw [← c.counts]
  cases h : (inventory table).lookup r.entry.name with
  | some bands =>
    obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have hit : (r.entry.name,bands) ∈ inventory table := by rw [eq]; simp
    obtain ⟨s,listed,same⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
    have distinct := AssetABI.unique (key := name) c.unique listed mem (congrArg Prod.fst same)
    subst s
    exact (congrArg Prod.snd same).symm
  | none =>
    suffices sizes r.body = point 0 from this.symm
    apply Classical.byContradiction
    intro diff
    have hit : (r.entry.name,sizes r.body) ∈ inventory table :=
      List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r,mem,rfl⟩,by simpa using diff⟩
    have no := List.lookup_eq_none_iff.mp h _ hit
    simp at no

theorem Checked.length (c : Checked entries table) (mem : r ∈ table) :
    Has (expected r.entry.name) n ↔ ∃ word, Runs r.entry.name r.body word ∧ word.length = n := by
  rw [c.row mem,PathSpectrum.sizes_iff r.entry.name]

theorem Checked.exact (c : Checked entries table) (mem : r ∈ table) :
    r.accept ops = true ↔ permits r.entry.name ops = true := by
  have ok := List.all_eq_true.mp c.routes.checks r mem
  rw [permits_iff,c.length mem]
  constructor
  · intro pass
    obtain ⟨word,run,rfl⟩ := (AssetPath.accepts_iff ..).mp pass
    exact ⟨⟨word,run,by rw [List.length_map]⟩,(Rule.allowed ok run).shape⟩
  rintro ⟨⟨word,run,len⟩,shape⟩
  cases split : policy r.entry.name with
  | some orders =>
    rw [Shape,split] at shape
    exact (Rule.exact_order ok split).mpr shape
  | none =>
    have actual := (Rule.allowed ok run).shape
    rw [Shape,split] at shape actual
    apply (AssetPath.accepts_iff ..).mpr
    refine ⟨word,run,?_⟩
    calc
      ops = List.replicate ops.length .transfer := List.eq_replicate_of_mem shape
      _ = List.replicate (word.map Site.kind).length .transfer := by rw [List.length_map,len]
      _ = word.map Site.kind := (List.eq_replicate_of_mem actual).symm

theorem Checked.matches (c : Checked entries table) (e : Entry) (ops : List Op) :
    AssetPath.matchesRule table e ops = true ↔ e ∈ entries ∧ permits e.name ops = true := by
  rw [AssetPath.matchesRule,List.any_eq_true,← c.routes.inventory,List.mem_map]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,mem,rfl,pass⟩
    exact ⟨⟨r,mem,rfl⟩,(c.exact mem).mp pass⟩
  rintro ⟨⟨r,mem,rfl⟩,pass⟩
  exact ⟨r,mem,rfl,(c.exact mem).mpr pass⟩

end SoraSwap.PathCounts
