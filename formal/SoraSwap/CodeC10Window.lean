/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Boundary

/-!
Detection of an exact credential across arbitrary byte partitions.
A crossing match uses at most the needle length minus one bytes from
the previous input. This includes the ASCII case folding used for hex.
-/
namespace SoraSwap.CodeC10Window
open CodeC10Boundary (Forbidden Clean Separate clean_append)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {x y l : Bytes} {c : Codecs} {k : Credentials} {w : Nat}

def keep (w : Nat) (x : Bytes) := x.drop (x.length - w)

theorem bound (w : Nat) (x : Bytes) : (keep w x).length ≤ w := by
  simp only [keep, List.length_drop]
  omega

theorem retain {f : UInt8 → UInt8} (h : List.IsSuffix l (x.map f))
    (short : l.length ≤ w) : List.IsSuffix l ((keep w x).map f) := by
  rw [List.suffix_iff_eq_drop] at h ⊢
  simp only [keep, List.length_map, List.length_drop, List.map_drop, List.drop_drop]
  rw [List.length_map] at h
  rw [show x.length - w + (x.length - (x.length - w) - l.length) =
      x.length - l.length by omega]
  exact h

theorem window (fits : ∀ f n, Forbidden c k f n → n.length ≤ w + 1) (x y : Bytes) :
    Clean c k (x ++ y) ↔ Clean c k x ∧ Clean c k (keep w x ++ y) := by
  have sub : List.IsSuffix (keep w x) x := List.drop_suffix ..
  constructor
  · intro clean
    refine ⟨(clean_append.mp clean).1, ?_⟩
    have tail : List.IsSuffix (keep w x ++ y) (x ++ y) := by
      obtain ⟨pre, eq⟩ := sub
      exact ⟨pre, by rw [← List.append_assoc, eq]⟩
    exact fun f n hit found => clean f n hit (found.trans (tail.map f).isInfix)
  · rintro ⟨ok, last⟩
    obtain ⟨_, right, apart⟩ := clean_append.mp last
    refine clean_append.mpr ⟨ok, right, ?_⟩
    intro f n hit a b ha hb eq left
    have fit := fits f n hit
    rw [eq, List.length_append] at fit
    have pos := List.length_pos_iff.mpr hb
    exact apart f n hit a b ha hb eq (retain left (by omega))

end SoraSwap.CodeC10Window
