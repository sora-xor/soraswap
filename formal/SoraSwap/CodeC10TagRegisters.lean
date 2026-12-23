/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ScrubReplayTree

/-! Architectural register projection. Model data and tags only. The
opaque dirty bit, recorder and other diagnostic metadata are supplied
at cleanup. All source operands are sampled before any destination edit. -/
namespace SoraSwap.CodeC10TagRegisters
open CodeC10BytePC (Word)
open CodeC10ScrubRegisters (File valid secret)
open CodeC10GuestISA (Alu calculate)
open CodeC10WordMemory (put effective)
open CodeC10ControlStep (read)

def mark (tags : Nat → Bool) (d : Nat) (tag : Bool) : Nat → Bool :=
  fun i => if i = d ∧ d ≠ 0 then tag else tags i

def write (f : File) (d : Nat) (value : Word) (tag : Bool) : File :=
  {f with words := put f.words d value, tags := mark f.tags d tag}

def binary (f : File) (op : Alu) (d x y : Nat) :=
  write f d (calculate op (read f.words x) (read f.words y)) (f.tags x || f.tags y)

def immediate (f : File) (op : Alu) (d x : Nat) (k : Int) :=
  write f d (calculate op (read f.words x) (BitVec.ofInt 64 k)) (f.tags x)

structure Same (f g : File) : Prop where
  tags : f.tags = g.tags
  clear : ∀ i, ¬secret f i → f.words i = g.words i

variable {f g : File} {x d i : Nat} {a b : Word} {tag : Bool}

theorem zero (f : File) (a : Word) (tag : Bool) : write f 0 a tag = f := by
  unfold write put mark
  simp

theorem preserved (ok : valid f) : valid (write f d a tag) := by
  simp only [valid,write,put,mark] at *
  by_cases h : d = 0 <;> simp [h,Ne.symm,ok.1,ok.2]

theorem atDest (h : d ≠ 0) (f : File) (a : Word) (tag : Bool) :
    (write f d a tag).words d = a ∧ (write f d a tag).tags d = tag := by
  simp [write,put,mark,h]

theorem other (h : i ≠ d) (f : File) (a : Word) (tag : Bool) :
    (write f d a tag).words i = f.words i ∧ (write f d a tag).tags i = f.tags i := by
  simp [write,put,mark,h]

theorem reads (eq : Same f g) (pub : f.tags x = false) :
    read f.words x = read g.words x := by
  have same := eq.clear x (by simp [secret,pub])
  simp [CodeC10ControlStep.read,same]

theorem address (eq : Same f g) (pub : f.tags x = false) (k : Int) :
    effective f.words x k = effective g.words x k := by
  simp only [effective,reads eq pub]

theorem written (eq : Same f g) (reg : d < 32) (pub : tag = false → a = b) :
    Same (write f d a tag) (write g d b tag) := by
  refine ⟨by simp only [write,eq.tags],?_⟩
  intro j seen
  by_cases hit : j = d
  · subst j
    by_cases z : d = 0
    · subst d
      rw [zero,zero] at *
      exact eq.clear _ seen
    · have vis : tag = false := by
        cases tag
        · rfl
        · exact False.elim (seen ⟨Nat.pos_of_ne_zero z,reg,(atDest z f a true).2⟩)
      rw [(atDest z _ _ _).1,(atDest z _ _ _).1,pub vis]
  · rw [(other hit _ _ _).1,(other hit _ _ _).1]
    exact eq.clear j (by simpa only [secret,(other hit _ _ _).2] using seen)

theorem joined (eq : Same f g) (reg : d < 32) (op : Alu) (x y : Nat) :
    Same (binary f op d x y) (binary g op d x y) := by
  simp only [binary,← eq.tags]
  apply written eq reg
  intro off
  simp only [Bool.or_eq_false_iff] at off
  rw [reads eq off.1,reads eq off.2]

theorem unary (eq : Same f g) (reg : d < 32) (op : Alu) (x : Nat) (k : Int) :
    Same (immediate f op d x k) (immediate g op d x k) := by
  simp only [immediate,← eq.tags]
  apply written eq reg
  intro off
  rw [reads eq off]

end SoraSwap.CodeC10TagRegisters
