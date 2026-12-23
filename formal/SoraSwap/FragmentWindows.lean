/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentBudget

/-!
Reject a protected target if an observer can assemble any contiguous
window at least as long as the threshold. For a shorter target the whole
target is the only window. Only exact-width windows need to be searched,
by closure of reconstruction under taking a prefix.
-/
namespace SoraSwap.FragmentWindows
open FragmentBudget (Bytes Assembled excludes excludes_iff)

variable {views other : List Bytes} {k l threshold next : Nat} {target part : Bytes}

def windows (threshold : Nat) (target : Bytes) :=
  let width := min threshold target.length
  (List.range (target.length - width + 1)).map fun i => (target.drop i).take width

def check (views : List Bytes) (k threshold : Nat) (target : Bytes) :=
  decide (0 < k ∧ 0 < threshold ∧ target ≠ []) &&
    (windows threshold target).all (excludes views k)

def Safe (views : List Bytes) (k threshold : Nat) (target : Bytes) :=
  0 < k ∧ 0 < threshold ∧ target ≠ [] ∧
    ∀ part, List.IsInfix part target → min threshold target.length ≤ part.length →
      ¬ Assembled views k part

theorem member_iff :
    part ∈ windows threshold target ↔
      List.IsInfix part target ∧ part.length = min threshold target.length := by
  simp only [windows,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,le,rfl⟩
    refine ⟨(List.take_prefix _ _).isInfix.trans (List.drop_suffix i target).isInfix,?_⟩
    rw [List.length_take,List.length_drop]
    omega
  · rintro ⟨⟨a,b,rfl⟩,len⟩
    refine ⟨a.length,?_,?_⟩
    · simp only [List.length_append] at len ⊢
      omega
    · rw [← len,List.append_assoc,List.drop_left,List.take_left]

theorem check_iff : check views k threshold target = true ↔ Safe views k threshold target := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,member_iff,excludes_iff]
  constructor
  · rintro ⟨⟨count,pos,nonempty⟩,all⟩
    refine ⟨count,pos,nonempty,?_⟩
    intro p sub long found
    let width := min threshold target.length
    exact all (p.take width) ⟨(List.take_prefix width p).isInfix.trans sub,
      by rw [List.length_take,Nat.min_eq_left long]⟩ (found.take width)
  · rintro ⟨count,pos,nonempty,all⟩
    exact ⟨⟨count,pos,nonempty⟩,fun p h => all p h.1 (Nat.le_of_eq h.2.symm)⟩

theorem whole (safe : Safe views k threshold target) : ¬ Assembled views k target :=
  safe.2.2.2 target ⟨[],[],by simp⟩ (Nat.min_le_right _ _)

theorem rejects (h : Assembled views k target) : check views k threshold target = false := by
  exact Bool.eq_false_iff.mpr fun ok => whole (check_iff.mp ok) h

theorem rejectsPart (sub : List.IsInfix part target)
    (len : min threshold target.length ≤ part.length) (h : Assembled views k part) :
    check views k threshold target = false := by
  exact Bool.eq_false_iff.mpr fun ok => (check_iff.mp ok).2.2.2 part sub len h

theorem restricted (ok : check other l threshold target = true)
    (sub : views ⊆ other) (le : k ≤ l) (pos : 0 < k) : check views k threshold target = true := by
  obtain ⟨_,valid,nonempty,all⟩ := check_iff.mp ok
  exact check_iff.mpr ⟨pos,valid,nonempty,fun p part len h => all p part len (h.mono sub le)⟩

theorem relaxed (ok : check views k threshold target = true)
    (le : threshold ≤ next) : check views k next target = true := by
  obtain ⟨count,pos,nonempty,all⟩ := check_iff.mp ok
  exact check_iff.mpr ⟨count,Nat.lt_of_lt_of_le pos le,nonempty,fun p part len =>
    all p part (by omega)⟩

theorem short (bound : target.length ≤ threshold) :
    check views k threshold target = true ↔
      0 < k ∧ 0 < threshold ∧ target ≠ [] ∧ excludes views k target = true := by
  rw [check_iff,excludes_iff]
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2.1,whole h⟩
  · rintro ⟨count,pos,nonempty,h⟩
    refine ⟨count,pos,nonempty,?_⟩
    intro p sub len
    rw [Nat.min_eq_right bound] at len
    rwa [sub.eq_of_length_le len]

theorem invalid (bad : k = 0 ∨ threshold = 0 ∨ target = []) :
    check views k threshold target = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨count,pos,nonempty,_⟩ := check_iff.mp ok
  rcases bad with hk | ht | nil
  · exact (Nat.ne_of_gt count) hk
  · exact (Nat.ne_of_gt pos) ht
  · exact nonempty nil

/-- With valid inputs, a rejection always has a witness at the exact
requested width (or the full length for a short target). -/
theorem rejection_iff (count : 0 < k) (pos : 0 < threshold) (nonempty : target ≠ []) :
    check views k threshold target = false ↔
      ∃ p, List.IsInfix p target ∧ p.length = min threshold target.length ∧ Assembled views k p := by
  constructor
  · intro fail
    have valid : 0 < k ∧ 0 < threshold ∧ target ≠ [] := ⟨count,pos,nonempty⟩
    rw [check,decide_eq_true valid,Bool.true_and,List.all_eq_false] at fail
    obtain ⟨p,mem,found⟩ := fail
    obtain ⟨sub,len⟩ := member_iff.mp mem
    exact ⟨p,sub,len,FragmentBudget.assemble_iff.mp (by simpa [excludes] using found)⟩
  · rintro ⟨_,sub,len,found⟩
    exact rejectsPart sub (Nat.le_of_eq len.symm) found

end SoraSwap.FragmentWindows
