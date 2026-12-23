/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedWorld

/-! Convert ranks and adjacent boundary keys to a complete half-open
interval. Rows are in the native byte order of table then bare key. -/
namespace SoraSwap.KeyedInterval
open KeyedWorld (Position Row World rows Ordered)
open StateRoot (Bytes)

structure Span where
  table : Bytes
  lower : Bytes
  upper : Option Bytes

def Span.first (s : Span) : Position := ⟨s.table,s.lower⟩

def Span.stop (s : Span) (p : Position) :=
  s.table < p.table ∨ s.table = p.table ∧ s.upper.any (fun u => decide (¬ p.key < u)) = true

def Span.inside (s : Span) (p : Position) :=
  p.table = s.table ∧ ¬ p.key < s.lower ∧ s.upper.all (fun u => decide (p.key < u)) = true

instance (s p) : Decidable (Span.inside s p) := by unfold Span.inside; infer_instance
instance (s p) : Decidable (Span.stop s p) := by unfold Span.stop; infer_instance

def Span.whole (table : Bytes) : Span := ⟨table,[],none⟩

def Sorted (rs : List Row) := rs.Pairwise (fun x y => x.pos.before y.pos)

def Consecutive (all part : List Row) (start : Nat) :=
  ∀ i x, part[i]? = some x → all[start+i]? = some x

def Bracket (s : Span) (all : List Row) (start stop : Nat) :=
  (start = 0 ∨ ∃ i x, start = i+1 ∧ all[i]? = some x ∧ x.pos.before s.first) ∧
  (stop = all.length ∨ ∃ x, all[stop]? = some x ∧ s.stop x.pos)

def Exact (s : Span) (all part : List Row) :=
  Sorted part ∧ ∀ x, x ∈ part ↔ x ∈ all ∧ s.inside x.pos

variable {s : Span} {all part : List Row} {i j start : Nat} {x y : Row} {a b : Position}

theorem whole {table : Bytes} : (Span.whole table).inside a ↔ a.table = table := by
  simp [Span.inside,Span.whole]

theorem ordered (ok : Sorted all) (left : all[i]? = some x)
    (right : all[j]? = some y) (lt : i < j) : x.pos.before y.pos := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp left
  obtain ⟨hj,rfl⟩ := List.getElem?_eq_some_iff.mp right
  exact List.pairwise_iff_getElem.mp ok i j hi hj lt

theorem earlier (lo : b.before s.first) (le : a = b ∨ a.before b) :
    ¬ s.inside a := by
  rintro ⟨table,key,_⟩
  change b.table < s.table ∨ b.table = s.table ∧ b.key < s.lower at lo
  rcases le with rfl|lt
  · rcases lo with no|yes
    · rw [table] at no
      exact Std.lt_irrefl no
    · exact key yes.2
  · rcases lt with h|⟨eq,h⟩
    · rw [table] at h
      rcases lo with no|yes
      · exact Std.Asymm.asymm _ _ h no
      · rw [yes.1] at h
        exact Std.lt_irrefl h
    · rcases lo with no|yes
      · rw [← eq,table] at no
        exact Std.lt_irrefl no
      · exact key (Trans.trans h yes.2)

theorem later (hi : s.stop a) (le : a = b ∨ a.before b) : ¬ s.inside b := by
  rintro ⟨table,_,key⟩
  have cmp : a.table = b.table ∧ (a.key = b.key ∨ a.key < b.key) := by
    rcases le with rfl|lt
    · exact ⟨rfl,.inl rfl⟩
    · rcases lt with h|⟨t,k⟩
      · rw [table] at h
        rcases hi with no|yes
        · exact False.elim (Std.Asymm.asymm _ _ h no)
        · rw [yes.1] at h
          exact False.elim (Std.lt_irrefl h)
      · exact ⟨t,.inr k⟩
  rcases hi with h|⟨_,outside⟩
  · rw [cmp.1,table] at h
    exact Std.lt_irrefl h
  cases atU : s.upper with
  | none => simp [atU] at outside
  | some u =>
    simp [atU] at outside key
    apply outside
    rcases cmp.2 with eq|lt
    · rw [eq]; exact key
    · exact Trans.trans lt key

theorem complete (sorted : Sorted all) (startAt : Bracket s all start (start + part.length))
    (seq : Consecutive all part start) (inside : ∀ x ∈ part, s.inside x.pos) :
    Exact s all part := by
  constructor
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    exact ordered sorted (seq i _ (List.getElem?_eq_getElem hi))
      (seq j _ (List.getElem?_eq_getElem hj)) (by omega)
  · intro r
    constructor
    · intro mem
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
      exact ⟨List.mem_of_getElem? (seq i _ atI),inside r mem⟩
    · rintro ⟨mem,inSpan⟩
      obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp mem
      have index := (List.getElem?_eq_some_iff.mp atI).choose
      have lower : start ≤ i := by
        rcases startAt.1 with first|⟨j,x,here,hit,out⟩
        · omega
        by_cases h : j < i
        · omega
        exact False.elim (earlier out (a := r.pos) (by
          by_cases eq : i = j
          · subst j
            cases Option.some.inj (atI.symm.trans hit)
            exact Or.inl rfl
          · exact Or.inr (ordered sorted atI hit (by omega))) inSpan)
      have upper : i < start + part.length := by
        rcases startAt.2 with last|⟨x,hit,out⟩
        · omega
        by_cases h : i < start + part.length
        · exact h
        exact False.elim (later out (b := r.pos) (by
          by_cases eq : i = start + part.length
          · rw [← eq] at hit
            cases Option.some.inj (atI.symm.trans hit)
            exact Or.inl rfl
          · exact Or.inr (ordered sorted hit atI (by omega))) inSpan)
      have bound : i - start < part.length := by omega
      have same := seq _ _ (List.getElem?_eq_getElem bound)
      rw [Nat.add_sub_of_le lower,atI] at same
      exact Option.some.inj same ▸ List.getElem_mem bound

end SoraSwap.KeyedInterval
