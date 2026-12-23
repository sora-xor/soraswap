/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteMachine
import SoraSwap.SiteInventory
import SoraSwap.AmountRoute
import SoraSwap.AssetRuleIdentity

/-!
For each operation kind word, count the distinct successful words of
labelled write sites that project to it. Repeated paths producing the
same word count once. The census excludes the TWAMM tick, whose complete
site language grows exponentially with the number of fills.
-/
namespace SoraSwap.SiteCensus
open AssetAccess (Op)
open AssetPath (Rule Site Runs)
open AssetRuleIdentity (Unique name)
open SiteMachine (words words_iff)
open SiteInventory (ambiguous)

def candidates (r : Rule) (ops : List Op) :=
  (words r.entry.name r.body).filter fun w => decide (w.map Site.kind = ops)

def patterns (r : Rule) :=
  ((words r.entry.name r.body).map (List.map Site.kind)).eraseDups

def rows (r : Rule) :=
  (patterns r).map fun ops => (r.entry.name,ops,(candidates r ops).length)

def writer (r : Rule) := (patterns r).any fun ops => !ops.isEmpty

def multiple (r : Rule) := (rows r).any fun p => decide (1 < p.2.2)

def scope (table : List Rule) := table.filter fun r => r.entry.name != AmountRoute.root

abbrev Row := String × List Op × Nat

def place (p : Row) : List Row → List Row
  | [] => [p]
  | q :: qs =>
    if p.2.1.length ≤ q.2.1.length then p :: q :: qs else q :: place p qs

def listed (table : List Rule) :=
  (scope table).flatMap fun r =>
    ((rows r).filter fun p => decide (1 < p.2.2)).foldr place []

abbrev Checked (table : List Rule) :=
  (scope table).length = 369 ∧
  ((scope table).filter writer).length = 86 ∧
  ((scope table).filter fun r => !multiple r).length = 345 ∧
  ((scope table).filter fun r => writer r && !multiple r).length = 62 ∧
  ((scope table).filter multiple).length = 24 ∧
  (((scope table).flatMap rows).filter fun p => p.2.2 == 1).length = 433 ∧
  (listed table).length = 51 ∧
  ((scope table).flatMap fun r => words r.entry.name r.body).length = 707 ∧
  listed table = ambiguous

variable {table : List Rule} {r : Rule} {ops : List Op} {w : List Site} {n : Nat}

def Matches (r : Rule) (ops : List Op) (w : List Site) :=
  Runs r.entry.name r.body w ∧ w.map Site.kind = ops

theorem candidates_iff : w ∈ candidates r ops ↔ Matches r ops w := by
  rw [candidates,List.mem_filter,words_iff,decide_eq_true_eq,Matches]

theorem distinct : (candidates r ops).Nodup :=
  (SiteMachine.distinct ..).sublist List.filter_sublist

theorem accepted : r.accept ops = true ↔ 0 < (candidates r ops).length := by
  rw [Rule.accept,AssetPath.accepts_iff]
  constructor
  · rintro ⟨w,path,rfl⟩
    exact List.length_pos_of_mem (candidates_iff.mpr ⟨path,rfl⟩)
  intro pos
  obtain ⟨w,mem⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨path,same⟩ := candidates_iff.mp mem
  exact ⟨w,path,same.symm⟩

theorem singleton : candidates r ops = [w] ↔
    Matches r ops w ∧ ∀ u, Matches r ops u → u = w := by
  constructor
  · intro eq
    simp [← candidates_iff,eq]
  rintro ⟨ok,only⟩
  have mem := candidates_iff.mpr ok
  have nd := distinct (r := r) (ops := ops)
  cases h : candidates r ops with
  | nil => rw [h] at mem; contradiction
  | cons x xs =>
    have same := only x (candidates_iff.mp (by rw [h]; exact List.mem_cons_self))
    subst x
    rw [h,List.nodup_cons] at nd
    have empty : xs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro u hit
      have eq := only _ (candidates_iff.mp (by rw [h]; exact List.mem_cons_of_mem _ hit))
      exact nd.1 (eq ▸ hit)
    rw [empty]

theorem unique_iff : (candidates r ops).length = 1 ↔
    ∃ w, Matches r ops w ∧ ∀ u, Matches r ops u → u = w := by
  simp only [List.length_eq_one_iff,singleton]

theorem different : 1 < (candidates r ops).length ↔
    ∃ u v, Matches r ops u ∧ Matches r ops v ∧ u ≠ v := by
  constructor
  · intro lt
    have nd := distinct (r := r) (ops := ops)
    cases eq : candidates r ops with
    | nil => rw [eq] at lt; contradiction
    | cons u us =>
      cases us with
      | nil => rw [eq] at lt; contradiction
      | cons v vs =>
        rw [eq,List.nodup_cons,List.mem_cons] at nd
        exact ⟨u,v,candidates_iff.mp (by rw [eq]; simp),
          candidates_iff.mp (by rw [eq]; simp),fun bad => nd.1 (.inl bad)⟩
  rintro ⟨u,v,one,two,ne⟩
  have pos := List.length_pos_of_mem (candidates_iff.mpr one)
  have notOne : (candidates r ops).length ≠ 1 := by
    intro size
    obtain ⟨_,_,only⟩ := unique_iff.mp size
    exact ne ((only _ one).trans (only _ two).symm)
  omega

theorem patterns_iff : ops ∈ patterns r ↔ r.accept ops = true := by
  simp only [patterns,List.mem_eraseDups,List.mem_map,words_iff,Rule.accept,
    AssetPath.accepts_iff,eq_comm (a := ops)]

theorem nodup : (patterns r).Nodup :=
  SiteMachine.nodup _

theorem writer_iff : writer r = true ↔ ∃ w, Runs r.entry.name r.body w ∧ w ≠ [] := by
  simp only [writer,List.any_eq_true,patterns_iff,Rule.accept,AssetPath.accepts_iff,
    Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨_,⟨w,path,rfl⟩,ne⟩
    exact ⟨w,path,fun nil => ne (by rw [nil]; rfl)⟩
  rintro ⟨w,path,ne⟩
  exact ⟨_,⟨w,path,rfl⟩,fun nil => ne (List.map_eq_nil_iff.mp nil)⟩

theorem multiple_iff : multiple r = true ↔
    ∃ ops u v, Matches r ops u ∧ Matches r ops v ∧ u ≠ v := by
  simp only [multiple,rows,List.any_eq_true,List.mem_map,patterns_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨ops,_,rfl⟩,many⟩
    exact ⟨ops,different.mp many⟩
  rintro ⟨ops,seen⟩
  have many := different.mpr seen
  exact ⟨_,⟨ops,accepted.mpr (by omega),rfl⟩,many⟩

private theorem insertion (p : Row) (xs : List Row) : (place p xs).Perm (p :: xs) := by
  induction xs with
  | nil => exact .refl _
  | cons q qs ih =>
    rw [place]
    split
    · exact .refl _
    exact (ih.cons q).trans (.swap _ _ _)

theorem sorted (xs : List Row) : (xs.foldr place []).Perm xs := by
  induction xs with
  | nil => exact .refl _
  | cons p ps ih => exact (insertion _ _).trans (ih.cons _)

theorem listed_iff (unique : Unique table) (mem : r ∈ table)
    (small : r.entry.name ≠ AmountRoute.root) :
    (r.entry.name,ops,n) ∈ listed table ↔ 1 < n ∧ (candidates r ops).length = n := by
  rw [listed,List.mem_flatMap]
  constructor
  · rintro ⟨s,inside,hit⟩
    obtain ⟨row,many⟩ := List.mem_filter.mp ((sorted _).mem_iff.mp hit)
    obtain ⟨ys,_,eq⟩ := List.mem_map.mp row
    obtain ⟨same,rest⟩ := Prod.mk.inj eq
    have ident : s = r := AssetABI.unique (key := name) unique
      (List.mem_filter.mp inside).1 mem same
    subst s
    obtain ⟨rfl,size⟩ := Prod.mk.inj rest
    exact ⟨of_decide_eq_true many,size⟩
  rintro ⟨many,size⟩
  refine ⟨r,List.mem_filter.mpr ⟨mem,bne_iff_ne.mpr small⟩,(sorted _).mem_iff.mpr ?_⟩
  refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ops,patterns_iff.mpr (accepted.mpr ?_),?_⟩,
    decide_eq_true many⟩
  · omega
  rw [size]

theorem Checked.count (c : Checked table) (unique : Unique table) (mem : r ∈ table)
    (small : r.entry.name ≠ AmountRoute.root) :
    (r.entry.name,ops,n) ∈ ambiguous ↔ 1 < n ∧ (candidates r ops).length = n := by
  rw [← c.2.2.2.2.2.2.2.2,listed_iff unique mem small]

theorem Checked.single (c : Checked table) (unique : Unique table) (mem : r ∈ table)
    (small : r.entry.name ≠ AmountRoute.root) (ok : r.accept ops = true) :
    (candidates r ops).length = 1 ↔ ∀ n, (r.entry.name,ops,n) ∉ ambiguous := by
  have pos := accepted.mp ok
  simp only [c.count unique mem small]
  constructor
  · intro size n hit
    omega
  intro one
  have bounded := one (candidates r ops).length
  omega

theorem Checked.ambiguity (c : Checked table) (unique : Unique table) (mem : r ∈ table)
    (small : r.entry.name ≠ AmountRoute.root) :
    (∃ n, (r.entry.name,ops,n) ∈ ambiguous) ↔
    ∃ u v, Matches r ops u ∧ Matches r ops v ∧ u ≠ v := by
  rw [← different]
  simp only [c.count unique mem small]
  exact ⟨fun ⟨_,many,eq⟩ => eq.symm ▸ many,fun many => ⟨_,many,rfl⟩⟩

end SoraSwap.SiteCensus
