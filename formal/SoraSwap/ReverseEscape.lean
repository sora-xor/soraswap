/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseCursor

/-! Locate the only two ways an escape can consume a later backslash.
Six bytes of lookahead beyond the gap determine the entire step. -/
namespace SoraSwap.ReverseEscape
open Privacy (Bytes)
open OutputEscapes (next unicode unit digit)

def Boundary (xs : Bytes) := xs = [] ∨ ∃ tail, xs = 92 :: tail

variable {xs gap rest : Bytes} {n : Nat}

theorem digits (ok : unit xs = some n) :
    5 ≤ xs.length ∧ 92 ∉ xs.take 5 ∧ xs.head? = some 117 := by
  unfold unit at ok
  split at ok
  · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨a,ha,b,hb,c,hc,d,hd,_⟩ := ok
    have neq {u k} (h : digit u = some k) : 92 ≠ u := by rintro rfl; contradiction
    simp [neq ha, neq hb, neq hc, neq hd]
  · contradiction

theorem lowUnit (h : unit xs = some n) (lo : 56320 ≤ n) :
    (next 92 xs).1 = 5 := by
  have head : xs.head?.bind OutputEscapes.short = none := by rw [(digits h).2.2]; rfl
  simp only [next,ite_true,head,unicode,h]
  split
  · rfl
  · split <;> try rfl
    split <;> simp [Nat.not_lt_of_ge lo]

theorem shape (x : Bytes) :
    (next 92 x).1 = 0 ∨ (next 92 x).1 = 1 ∨
    (5 ≤ x.length ∧ 92 ∉ x.take 5 ∧
      ((next 92 x).1 = 5 ∨
        ((next 92 x).1 = 11 ∧ ∃ t, x.drop 5 = 92 :: t ∧ (next 92 t).1 = 5))) := by
  unfold next
  rw [ite_eq_left rfl]
  split
  · exact .inr (.inl rfl)
  · unfold unicode
    cases h : unit x with
    | none => exact .inl rfl
    | some u =>
      have d := digits h
      refine .inr (.inr ⟨d.1,d.2.1,?_⟩)
      simp only
      split
      · exact .inl rfl
      · split
        · rename_i t eq
          split
          · rename_i v ok
            split
            · rename_i bounds
              exact .inr ⟨rfl,t,eq,lowUnit ok bounds.2.1⟩
            · exact .inl rfl
          · exact .inl rfl
        · exact .inl rfl

theorem space (boundary : Boundary rest) (sz : 5 ≤ (gap ++ rest).length)
    (none : 92 ∉ (gap ++ rest).take 5) : 5 ≤ gap.length := by
  rcases boundary with rfl|⟨r,rfl⟩
  · simpa using sz
  · apply Classical.byContradiction
    intro small
    rw [List.take_append] at none
    have pos : 5 - gap.length = (4 - gap.length) + 1 := by omega
    simp [pos] at none

theorem pair (plain : 92 ∉ gap) (bound : Boundary rest)
    (eq : (next 92 (gap ++ rest)).1 = 11) :
    gap.length = 5 ∧ ∃ t, rest = 92 :: t ∧ (next 92 t).1 = 5 := by
  rcases shape (gap ++ rest) with h | h | ⟨sz,no,h|⟨_,t,left,right⟩⟩ <;> try omega
  have len := space bound sz no
  have exactLen : gap.length = 5 := by
    apply Classical.byContradiction
    intro longer
    rw [List.drop_append_of_le_length len] at left
    have mem : (92 : UInt8) ∈ gap.drop 5 := by
      cases h : gap.drop 5 with
      | nil =>
        have l := congrArg List.length h
        simp only [List.length_drop,List.length_nil] at l
        omega
      | cons a bs =>
        rw [h,List.cons_append] at left
        exact List.mem_cons.mpr (.inl (List.cons.inj left).1.symm)
    exact plain ((List.drop_suffix ..).subset mem)
  refine ⟨exactLen,t,?_,right⟩
  simpa [List.drop_append_of_le_length len, ← exactLen] using left

theorem ordinary (bound : Boundary rest)
    (small : (next 92 (gap ++ rest)).1 ≠ 11) (someGap : gap ≠ []) :
    (next 92 (gap ++ rest)).1 ≤ gap.length := by
  have pos := List.length_pos_iff.mpr someGap
  rcases shape (gap ++ rest) with h | h | ⟨sz,no,h|⟨h,_⟩⟩ <;> try omega
  rw [h]
  exact space bound sz no

theorem look (plain : 92 ∉ gap) (bound : Boundary rest) :
    next 92 (gap ++ rest.take 6) = next 92 (gap ++ rest) := by
  have cut := OutputCuts.cut 92 (gap ++ rest.take 6) (rest.drop 6)
  rw [List.append_assoc,List.take_append_drop] at cut
  rcases cut with h | ⟨_,small,_,_⟩
  · exact h.2.symm
  have size := OutputCuts.consumed 92 (gap ++ rest)
  simp only [List.length_append,List.length_take] at size small
  by_cases eq : (next 92 (gap ++ rest)).1 = 11
  · have g := (pair plain bound eq).1
    omega
  rcases shape (gap ++ rest) with h | h | ⟨_,_,h|⟨h,_⟩⟩ <;> omega

end SoraSwap.ReverseEscape
