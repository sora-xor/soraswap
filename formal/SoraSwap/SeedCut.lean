/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedCompact

/-! A partial write may end inside a JSON escape. Such an unfinished
suffix starts with a backslash and cannot introduce an entire Base64
pattern in the whitespace-stripped view. -/
namespace SoraSwap.SeedCut
open Privacy (Bytes)
open OutputEscapes (decode next)
open SeedCompact (compact append inside size)
open LineDecoding (decode_cons)
variable {w x y z : Bytes}

theorem short (len : 40 ≤ w.length) (letters : (92 : UInt8) ∉ w)
    (small : y.length < 11) (hit : List.IsInfix w (compact (x ++ 92 :: y))) :
    List.IsInfix w (compact x) := by
  rw [append] at hit
  have limit := size (92 :: y)
  rw [List.length_cons] at limit
  rw [List.infix_append_iff] at hit
  rcases hit with h | h | ⟨a,b,e,tail,head⟩
  · exact h
  · have := h.length_le
    omega
  · cases b with
    | nil => simpa [e] using tail.isInfix
    | cons u us =>
      have h : u = 92 := by
        obtain ⟨r,eq⟩ := head
        have first := congrArg List.head? eq
        exact Option.some.inj first
      subst u
      exact False.elim (letters (by simp [e]))

theorem earlier (len : 40 ≤ w.length) (letters : (92 : UInt8) ∉ w) (prior x y : Bytes)
    (hit : List.IsInfix w (compact (prior ++ decode x))) :
    List.IsInfix w (compact (prior ++ decode (x ++ y))) := by
  cases hx : x with
  | nil =>
    rw [hx] at hit
    change List.IsInfix w (compact (prior ++ [])) at hit
    rw [List.append_nil] at hit
    exact hit.trans (inside (List.prefix_append _ _).isInfix)
  | cons b xs =>
    rw [hx] at hit
    rw [List.cons_append,decode_cons,← List.append_assoc]
    rcases OutputCuts.cut b xs y with ⟨fits,same⟩ | ⟨rfl,less,bound,unfinished⟩
    · rw [List.drop_append_of_le_length fits]
      rw [decode_cons,← same,← List.append_assoc] at hit
      exact earlier len letters _ _ _ hit
    · rw [unfinished] at hit
      exact (short len letters (by omega) hit).trans
        (inside ((List.prefix_append prior _).trans (List.prefix_append _ _)).isInfix)
termination_by x.length
decreasing_by simp [hx]; omega

theorem initial (len : 40 ≤ w.length) (letters : (92 : UInt8) ∉ w)
    (pre : List.IsPrefix x z) (hit : List.IsInfix w (compact (decode x))) :
    List.IsInfix w (compact (decode z)) := by
  obtain ⟨y,rfl⟩ := pre
  exact earlier len letters [] x y hit

end SoraSwap.SeedCut
