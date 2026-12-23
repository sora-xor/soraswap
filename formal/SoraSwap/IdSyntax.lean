/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientEcho

/-! Name syntax, UTF-8 limits and ordered two-label domains. The NFC and UTS #46 acceptance decisions are explicit inputs to the checked path. -/
namespace SoraSwap.IdSyntax

open ClientEcho (utf8)

structure Profile where
  nfc : String → Bool
  uts46 : String → Bool

def allowed (c : Char) : Bool :=
  let n := c.toNat
  decide (32 < n ∧ ¬ (127 ≤ n ∧ n ≤ 160) ∧
    n ∉ [0x061c,0x1680,0x200e,0x200f,0x2028,0x2029,0x202f,0x205f,0x3000] ∧
    ¬ (0x2000 ≤ n ∧ n ≤ 0x200a) ∧ ¬ (0x202a ≤ n ∧ n ≤ 0x202e) ∧
    ¬ (0x2066 ≤ n ∧ n ≤ 0x2069) ∧ c ∉ ['@','#','$'])

def Name (p : Profile) (s : String) :=
  0 < (utf8 s).length ∧ (utf8 s).length ≤ 255 ∧ s.toList.all allowed = true ∧ p.nfc s = true

def letter (c : Char) : Bool :=
  decide (('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9') ∨ c = '-' ∨ c = '_')

def Label (p : Profile) (s : String) :=
  0 < (utf8 s).length ∧ (utf8 s).length ≤ 63 ∧ '.' ∉ s.toList ∧
    s.toList.all letter = true ∧ s.toList.head? ≠ some '-' ∧ s.toList.getLast? ≠ some '-' ∧
    p.uts46 s = true

instance (p : Profile) (s : String) : Decidable (Name p s) := by unfold Name; infer_instance
instance (p : Profile) (s : String) : Decidable (Label p s) := by unfold Label; infer_instance

def literal (a b : String) := String.ofList (a.toList ++ '.' :: b.toList)

def separate (s : String) : Option (String × String) :=
  match s.toList.splitOn '.' with
  | [a,b] => some (String.ofList a,String.ofList b)
  | _ => none

variable {p : Profile} {a b x y s : String}

theorem parts (first : Label p a) (last : Label p b) :
    separate (literal a b) = some (a,b) := by
  rw [separate,literal,String.toList_ofList,List.splitOn_append_cons_self,
    List.splitOn_eq_singleton first.2.2.1,List.splitOn_eq_singleton last.2.2.1]
  simp

theorem distinct (aa : Label p a) (ab : Label p b) (xx : Label p x) (xy : Label p y)
    (same : literal a b = literal x y) : a = x ∧ b = y := by
  have h := parts aa ab
  rw [same,parts xx xy] at h
  exact Prod.mk.inj (Option.some.inj h).symm

theorem name_allowed (ok : Name p s) :
    p.nfc s = true ∧ ∀ c ∈ s.toList, c ∉ ['@','#','$'] := by
  refine ⟨ok.2.2.2,fun c h => ?_⟩
  have a := List.all_eq_true.mp ok.2.2.1 c h
  simp only [allowed,decide_eq_true_eq] at a
  exact a.2.2.2.2.2.2

theorem labels (first : Label p a) (last : Label p b) :
    p.uts46 a = true ∧ p.uts46 b = true ∧ (literal a b).toList.splitOn '.' = [a.toList,b.toList] := by
  refine ⟨first.2.2.2.2.2.2,last.2.2.2.2.2.2,?_⟩
  rw [literal,String.toList_ofList,List.splitOn_append_cons_self,
    List.splitOn_eq_singleton first.2.2.1,List.splitOn_eq_singleton last.2.2.1]
  rfl

end SoraSwap.IdSyntax
