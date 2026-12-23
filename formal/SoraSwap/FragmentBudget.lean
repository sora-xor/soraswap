/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-!
The observer may copy up to a specified number of nonempty contiguous
pieces from any of the supplied byte views. Gaps, overlap, arbitrary
order and reuse are allowed. The target is matched exactly. A view must
already contain any decoding or other transformation being assessed.
-/
namespace SoraSwap.FragmentBudget

abbrev Bytes := List UInt8

def Present (views : List Bytes) (piece : Bytes) :=
  ∃ v ∈ views, List.IsInfix piece v

inductive Assembled (views : List Bytes) : Nat → Bytes → Prop where
  | empty {k : Nat} : Assembled views k []
  | cons {k : Nat} {piece tail : Bytes} (present : Present views piece)
      (nonempty : piece ≠ []) (rest : Assembled views k tail) :
      Assembled views (k+1) (piece ++ tail)

variable {views other : List Bytes} {k l : Nat} {target piece tail : Bytes}

theorem Present.infix (h : Present views target) (sub : List.IsInfix piece target) :
    Present views piece := by
  obtain ⟨v,mem,inside⟩ := h
  exact ⟨v,mem,sub.trans inside⟩

theorem pieces_iff : Assembled views k target ↔
    ∃ ps : List Bytes, ps.length ≤ k ∧ ps.flatten = target ∧
      ∀ p ∈ ps, p ≠ [] ∧ Present views p := by
  constructor
  · intro h
    induction h with
    | empty => exact ⟨[],Nat.zero_le _,rfl,by simp⟩
    | @cons k p xs present ne _ ih =>
      obtain ⟨ps,len,rfl,every⟩ := ih
      refine ⟨p :: ps,Nat.succ_le_succ len,rfl,?_⟩
      intro q mem
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨ne,present⟩
      · exact every q rest
  · rintro ⟨ps,len,rfl,every⟩
    induction ps generalizing k with
    | nil => exact .empty
    | cons p ps ih =>
      cases k with
      | zero => simp at len
      | succ k =>
        obtain ⟨ne,present⟩ := every p List.mem_cons_self
        exact .cons present ne (ih (Nat.le_of_succ_le_succ len)
          (fun q mem => every q (List.mem_cons_of_mem _ mem)))

theorem Assembled.mono (h : Assembled views k target)
    (more : views ⊆ other) (le : k ≤ l) : Assembled other l target := by
  obtain ⟨ps,len,rfl,every⟩ := pieces_iff.mp h
  refine pieces_iff.mpr ⟨ps,Nat.le_trans len le,rfl,?_⟩
  intro p mem
  obtain ⟨ne,v,vis,inside⟩ := every p mem
  exact ⟨ne,v,more vis,inside⟩

theorem Assembled.append (left : Assembled views k piece) (right : Assembled views l tail) :
    Assembled views (k+l) (piece ++ tail) := by
  obtain ⟨ps,le,rfl,first⟩ := pieces_iff.mp left
  obtain ⟨qs,lt,rfl,second⟩ := pieces_iff.mp right
  refine pieces_iff.mpr ⟨ps ++ qs,by rw [List.length_append]; exact Nat.add_le_add le lt,
    List.flatten_append,?_⟩
  intro b mem
  exact (List.mem_append.mp mem).elim (first b) (second b)

theorem Present.single (h : Present views piece) : Assembled views 1 piece := by
  by_cases ne : piece = []
  · subst piece; exact .empty
  · simpa using Assembled.cons h ne (.empty (k := 0))

theorem Assembled.take (h : Assembled views k target) (i : Nat) :
    Assembled views k (target.take i) := by
  induction h generalizing i with
  | empty => simp [Assembled.empty]
  | @cons k p xs present ne _ ih =>
    rw [List.take_append]
    by_cases empty : p.take i = []
    · rw [empty,List.nil_append]
      exact (ih _).mono (fun _ mem => mem) (Nat.le_succ k)
    · exact .cons (present.infix (List.take_prefix i p).isInfix) empty (ih _)

theorem Assembled.drop (h : Assembled views k target) (i : Nat) :
    Assembled views k (target.drop i) := by
  induction h generalizing i with
  | empty => simp [Assembled.empty]
  | @cons k p xs present ne _ ih =>
    rw [List.drop_append]
    by_cases empty : p.drop i = []
    · rw [empty,List.nil_append]
      exact (ih _).mono (fun _ mem => mem) (Nat.le_succ k)
    · exact .cons (present.infix (List.drop_suffix i p).isInfix) empty (ih _)

theorem Assembled.prefix (h : Assembled views k target) (sub : List.IsPrefix piece target) :
    Assembled views k piece := by
  rw [List.prefix_iff_eq_take.mp sub]
  exact h.take _

theorem Assembled.suffix (h : Assembled views k target) (sub : List.IsSuffix piece target) :
    Assembled views k piece := by
  rw [List.suffix_iff_eq_drop.mp sub]
  exact h.drop _

theorem Assembled.infix (h : Assembled views k target) (sub : List.IsInfix piece target) :
    Assembled views k piece := by
  obtain ⟨a,b,rfl⟩ := sub
  exact (h.prefix (List.prefix_append _ b)).suffix (List.suffix_append a _)

/-- Count the shared initial bytes of two lists. -/
def common : Bytes → Bytes → Nat
  | a :: xs,b :: ys => if a = b then common xs ys + 1 else 0
  | _,_ => 0

/-- Compare against every starting offset of a view. -/
def scan (target : Bytes) : Bytes → Nat → Nat
  | [],best => best
  | a :: rest,best => scan target rest (max best (common target (a :: rest)))

def longest (views : List Bytes) (target : Bytes) :=
  views.foldl (fun best v => scan target v best) 0

theorem common_iff {v : Bytes} {i : Nat} :
    i ≤ common target v ↔ i ≤ target.length ∧ List.IsPrefix (target.take i) v := by
  induction i generalizing target v with
  | zero => simp
  | succ i ih =>
    cases target with
    | nil => simp [common]
    | cons a xs =>
      cases v with
      | nil => simp [common]
      | cons b ys =>
        by_cases eq : a = b
        · subst b; simp [common,ih]
        · simp [common,eq]

theorem scan_iff {v : Bytes} {best i : Nat} :
    i ≤ scan target v best ↔
      i ≤ best ∨ i ≤ target.length ∧ List.IsInfix (target.take i) v := by
  induction v generalizing best with
  | nil =>
    cases i <;> cases target <;> simp [scan]
  | cons a xs ih =>
    have m (x y : Nat) : i ≤ max x y ↔ i ≤ x ∨ i ≤ y := by omega
    rw [scan,ih,m,common_iff,List.infix_cons_iff]
    grind

theorem longest_iff {i : Nat} (positive : 0 < i) :
    i ≤ longest views target ↔ i ≤ target.length ∧ Present views (target.take i) := by
  have aux (vs : List Bytes) (best : Nat) :
      i ≤ vs.foldl (fun b v => scan target v b) best ↔
      i ≤ best ∨ i ≤ target.length ∧ Present vs (target.take i) := by
    induction vs generalizing best with
    | nil => simp [Present]
    | cons v vs ih =>
      rw [List.foldl_cons,ih,scan_iff]
      simp [Present]
      grind
  rw [longest,aux,or_iff_right (by omega)]

theorem maximal (h : Present views piece) (sub : List.IsPrefix piece target) :
    piece.length ≤ longest views target := by
  by_cases pos : 0 < piece.length
  · exact (longest_iff pos).mpr ⟨sub.length_le,by rwa [← List.prefix_iff_eq_take.mp sub]⟩
  · omega

/-- Dropping the longest available prefix drops at least the entire
first piece of any witness. The remaining suffix costs at most k pieces. -/
theorem greedy (ne : target ≠ []) :
    Assembled views (k+1) target ↔
      0 < longest views target ∧ Assembled views k (target.drop (longest views target)) := by
  constructor
  · intro h
    cases h with
    | empty => contradiction
    | @cons _ p xs present nonempty rest =>
      have le := maximal present (List.prefix_append p xs)
      refine ⟨Nat.lt_of_lt_of_le (List.length_pos_iff.mpr nonempty) le,?_⟩
      rw [List.drop_append,List.drop_eq_nil_of_le le,List.nil_append]
      exact rest.drop _
  · rintro ⟨pos,rest⟩
    have found := ((longest_iff pos).mp (Nat.le_refl _)).2
    have nonempty : target.take (longest views target) ≠ [] :=
      fun h => (List.take_eq_nil_iff.mp h).elim (Nat.ne_of_gt pos) ne
    have h := Assembled.cons found nonempty rest
    rwa [List.take_append_drop] at h

/-- Each round scans the available views once and recurs on a strict
suffix. There is no search over all partitions of the target. -/
def assemble (views : List Bytes) : Nat → Bytes → Bool
  | _,[] => true
  | 0,_ :: _ => false
  | k+1,x :: xs =>
    let len := longest views (x :: xs)
    decide (0 < len) && assemble views k ((x :: xs).drop len)

def excludes (views : List Bytes) (k : Nat) (target : Bytes) :=
  !assemble views k target

theorem assemble_iff : assemble views k target = true ↔ Assembled views k target := by
  induction k generalizing target with
  | zero =>
    cases target with
    | nil => exact ⟨fun _ => .empty,fun _ => rfl⟩
    | cons a xs => exact ⟨fun h => by contradiction,fun h => by cases h⟩
  | succ k ih =>
    cases target with
    | nil => exact ⟨fun _ => .empty,fun _ => rfl⟩
    | cons a xs => rw [assemble,greedy (by simp),Bool.and_eq_true,decide_eq_true_eq,ih]

theorem excludes_iff : excludes views k target = true ↔ ¬ Assembled views k target := by
  simp [excludes,← assemble_iff]

theorem one (ne : target ≠ []) : Assembled views 1 target ↔ Present views target := by
  refine ⟨?_,Present.single⟩
  intro h
  cases h with
  | empty => contradiction
  | cons present _ rest =>
    cases rest
    simpa using present

theorem rejects (h : Assembled views k target) : excludes views k target = false := by
  simp [excludes,assemble_iff.mpr h]

theorem failsJoin (left : Present views piece) (right : Present views tail)
    (enough : 2 ≤ k) : excludes views k (piece ++ tail) = false := by
  exact rejects ((left.single.append right.single).mono (fun _ mem => mem) enough)

theorem restricted (h : excludes other l target = true)
    (sub : views ⊆ other) (le : k ≤ l) : excludes views k target = true :=
  excludes_iff.mpr (fun found => excludes_iff.mp h (found.mono sub le))

theorem longer (h : excludes views k piece = true) (sub : List.IsInfix piece target) :
    excludes views k target = true :=
  excludes_iff.mpr (fun found => excludes_iff.mp h (found.infix sub))

end SoraSwap.FragmentBudget
