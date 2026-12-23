/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PathCounts
import SoraSwap.AssetPathLive

/-!
Count methods with no successful write, a mandatory write or both an
empty and a nonempty successful path. These are paths in the projection.
No branch feasibility or admission by the host is implied.
-/
namespace SoraSwap.PathCensus
open AssetAccess (Entry Reach)
open AssetPath (Rule Runs Live)
open PathIntervals (Has point)
open PathInventory (writers)
open PathCounts (Checked expected permits)

def writes (e : Entry) := expected e.name != point 0
def quiet (e : Entry) := !writes e
def required (e : Entry) := !permits e.name []
def optional (e : Entry) := writes e && permits e.name []

variable {entries : List Entry} {table : List Rule} {r : Rule} {e : Entry}

theorem listed (c : Checked entries table) :
    (entries.filter writes).map (fun e => (e.name,expected e.name)) = writers := by
  have shapes : entries.map (fun e => (e.name,expected e.name)) =
      table.map (fun r => (AssetRuleIdentity.name r,PathSpectrum.sizes r.body)) := by
    rw [← c.routes.inventory,List.map_map]
    apply List.map_congr_left
    intro r mem
    exact Prod.ext rfl (c.row mem)
  rw [← c.counts,PathCounts.inventory,← shapes,List.filter_map]
  rfl

theorem zero (c : Checked entries table) (mem : r ∈ table) :
    permits r.entry.name [] = true ↔ Runs r.entry.name r.body [] := by
  rw [← c.exact mem,Rule.accept,AssetPath.accepts_iff]
  simp [eq_comm (a := ([] : List AssetAccess.Op))]

private theorem empty_count (c : Checked entries table) (mem : e ∈ entries) :
    permits e.name [] = true ↔ Has (expected e.name) 0 := by
  rw [← c.routes.inventory] at mem
  obtain ⟨r,seen,rfl⟩ := List.mem_map.mp mem
  rw [zero c seen,c.length seen]
  simp

theorem writes_iff (c : Checked entries table) (mem : r ∈ table) :
    writes r.entry = true ↔ ∃ word, Runs r.entry.name r.body word ∧ word ≠ [] := by
  constructor
  · intro yes
    have positive : (writers.all fun p =>
        p.2.any fun b => decide (b.1 ≤ b.2 ∧ 0 < b.2)) = true := by decide +kernel
    have inside : r.entry ∈ entries := c.routes.inventory ▸ List.mem_map.mpr ⟨r,mem,rfl⟩
    have row : (r.entry.name,expected r.entry.name) ∈ writers := by
      rw [← listed c]
      exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside,yes⟩,rfl⟩
    obtain ⟨b,hit,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp positive _ row)
    obtain ⟨lo,pos⟩ := of_decide_eq_true ok
    obtain ⟨word,path,size⟩ := (c.length mem (n := b.2)).mp ⟨b,hit,lo,Nat.le_refl _⟩
    exact ⟨word,path,fun eq => (Nat.ne_of_gt pos) (size.symm.trans (by rw [eq]; rfl))⟩
  rintro ⟨word,path,ne⟩
  have hit := (c.length mem).mpr ⟨word,path,rfl⟩
  simp only [writes,bne_iff_ne]
  intro eq
  rw [eq,PathIntervals.singleton] at hit
  exact ne (List.length_eq_zero_iff.mp hit)

private theorem silent (c : Checked entries table) (mem : e ∈ entries)
    (none : ¬ writes e = true) : permits e.name [] = true := by
  have empty : expected e.name = point 0 := by simpa [writes] using none
  exact (empty_count c mem).mpr (by rw [empty,PathIntervals.singleton])

theorem quiet_iff (c : Checked entries table) (mem : r ∈ table) :
    quiet r.entry = true ↔ ∀ word, Runs r.entry.name r.body word ↔ word = [] := by
  rw [quiet,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · intro none word
    refine ⟨fun path => Decidable.byContradiction fun ne =>
      none ((writes_iff c mem).mpr ⟨_,path,ne⟩),?_⟩
    rintro rfl
    have inside : r.entry ∈ entries := c.routes.inventory ▸ List.mem_map.mpr ⟨r,mem,rfl⟩
    exact (zero c mem).mp (silent c inside none)
  intro only yes
  obtain ⟨word,path,ne⟩ := (writes_iff c mem).mp yes
  exact ne ((only _).mp path)

theorem required_iff (c : Checked entries table) (mem : r ∈ table) :
    required r.entry = true ↔ (∃ word, Runs r.entry.name r.body word) ∧
      ∀ word, Runs r.entry.name r.body word → word ≠ [] := by
  rw [required,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,zero c mem]
  constructor
  · intro none
    have yes : writes r.entry = true := by
      apply Decidable.byContradiction
      intro no
      have only := (quiet_iff c mem).mp (by simp [quiet,no])
      exact none ((only []).mpr rfl)
    obtain ⟨word,path,_⟩ := (writes_iff c mem).mp yes
    exact ⟨⟨_,path⟩,fun w run eq => none (eq ▸ run)⟩
  exact fun ⟨_,all⟩ path => all _ path rfl

theorem optional_iff (c : Checked entries table) (mem : r ∈ table) :
    optional r.entry = true ↔
      (∃ word, Runs r.entry.name r.body word ∧ word ≠ []) ∧ Runs r.entry.name r.body [] := by
  rw [optional,Bool.and_eq_true,writes_iff c mem,zero c mem]

theorem reach_iff (c : Checked entries table) (live : Live entries table) (mem : e ∈ entries) :
    writes e = true ↔ ∃ op, Reach e.plan op := by
  constructor
  · intro yes
    have inside := mem
    rw [← c.routes.inventory] at inside
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp inside
    obtain ⟨word,path,nonempty⟩ := (writes_iff c seen).mp yes
    obtain ⟨site,hit⟩ := List.exists_mem_of_ne_nil word nonempty
    exact ⟨site.kind,(live _ mem _).mpr ⟨r,seen,rfl,word,path,List.mem_map.mpr ⟨_,hit,rfl⟩⟩⟩
  rintro ⟨op,hit⟩
  obtain ⟨r,seen,rfl,word,path,used⟩ := (live _ mem _).mp hit
  exact (writes_iff c seen).mpr ⟨word,path,fun nil => by simp [nil] at used⟩

theorem totals (c : Checked entries table) (size : entries.length = 370) :
    (entries.filter quiet).length = 283 ∧ (entries.filter required).length = 23 ∧
    (entries.filter optional).length = 64 := by
  have count : (entries.filter writes).length = 87 := by
    rw [← List.length_map (f := fun e : Entry => (e.name,expected e.name)),listed c]
    decide +kernel
  have zeroes : (entries.filter optional).length = 64 := by
    have raw : (writers.filter fun p => p.2.any fun b => b.1 == 0).length = 64 := by
      decide +kernel
    rw [← listed c,List.filter_map,List.length_map,List.filter_filter] at raw
    refine Eq.trans (congrArg List.length (List.filter_congr ?_)) raw
    intro e mem
    apply Bool.eq_iff_iff.mpr
    simp [optional,empty_count c mem,Has,and_comm]
  have forced : (entries.filter writes).filter required = entries.filter required := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro e mem
    by_cases hit : writes e = true
    · simp [hit]
    simp [required,silent c mem hit]
  have full := (List.filter_append_perm writes entries).length_eq
  rw [List.length_append,count,size] at full
  have split := (List.filter_append_perm required (entries.filter writes)).length_eq
  rw [List.length_append,forced,List.filter_filter,count] at split
  simp only [required,Bool.not_not,Bool.and_comm] at split
  unfold quiet optional at *
  omega

end SoraSwap.PathCensus
