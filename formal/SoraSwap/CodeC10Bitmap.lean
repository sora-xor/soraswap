/- SPDX-License-Identifier: Apache-2.0 -/
import Std

/-! One initialization bit per guest byte. Split an interval at bitmap
byte boundaries with the same shifts and widths as IVM bitmap_spans.
All offsets and upper bounds here are relative to the active region. -/
namespace SoraSwap.CodeC10Bitmap

abbrev Byte := BitVec 8
abbrev Bits := Nat → Byte

structure Span where
  byte : Nat
  mask : Byte
  deriving DecidableEq, Repr

def width (lo hi : Nat) := min (8 - lo % 8) (hi - lo)
def first (lo hi : Nat) : Span :=
  ⟨lo / 8, (BitVec.allOnes 8 >>> (8 - width lo hi)) <<< (lo % 8)⟩

def splitAtByte (hi : Nat) : Nat → Nat → List Span
  | 0,_ => []
  | fuel+1,lo =>
    if lo < hi then first lo hi :: splitAtByte hi fuel (lo + width lo hi)
    else []

def spans (lo hi : Nat) := splitAtByte hi (hi-lo) lo
def marked (bits : Bits) (i : Nat) := (bits (i/8)).getLsbD (i%8)
def covers (p : Span) (i : Nat) := p.byte = i/8 ∧ p.mask.getLsbD (i%8) = true

def update (bits : Bits) (p : Span) : Bits :=
  fun j => if p.byte = j then bits j ||| p.mask else bits j

def write (bits : Bits) (lo hi : Nat) := (spans lo hi).foldl update bits
def test (bits : Bits) (p : Span) := ((bits p.byte) &&& p.mask) == p.mask
def initialized (bits : Bits) (lo hi : Nat) := (spans lo hi).all (test bits)
def empty : Bits := fun _ => 0

variable {lo hi i j size fuel : Nat} {p : Span}

theorem progress (active : lo < hi) :
    0 < width lo hi ∧ width lo hi ≤ 8 - lo % 8 ∧ lo + width lo hi ≤ hi := by
  unfold width
  omega

theorem mask (live : lo < hi) : covers (first lo hi) i ↔ lo ≤ i ∧ i < lo + width lo hi := by
  obtain ⟨pos,limit,extent⟩ := progress live
  simp only [covers,first,BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_allOnes,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    decide_eq_false_iff_not]
  omega

theorem offsets (bound : hi-lo ≤ fuel) :
    (∃ p ∈ splitAtByte hi fuel lo, covers p i) ↔ lo ≤ i ∧ i < hi := by
  induction fuel generalizing lo with
  | zero =>
    simp only [splitAtByte,List.not_mem_nil,false_and,exists_false,false_iff]
    omega
  | succ fuel ih =>
    by_cases yes : lo < hi
    · obtain ⟨pos,_,extent⟩ := progress yes
      have more := ih (lo := lo + width lo hi) (by omega)
      simp only [splitAtByte,ite_eq_left yes,List.mem_cons,or_and_right,exists_or,
        exists_eq_left,mask yes,more]
      omega
    · simp only [splitAtByte,ite_eq_right yes,List.not_mem_nil,false_and,exists_false,false_iff]
      omega

theorem exactSpans : (∃ p ∈ spans lo hi, covers p i) ↔ lo ≤ i ∧ i < hi :=
  offsets (Nat.le_refl _)

theorem allocation (ends : hi ≤ size) (mem : p ∈ spans lo hi) : p.byte < (size+7)/8 := by
  unfold spans at mem
  generalize hi - lo = n at mem
  induction n generalizing lo with
  | zero => contradiction
  | succ n ih =>
    rw [splitAtByte] at mem
    split at mem
    · rcases List.mem_cons.mp mem with rfl|tail
      · simp only [first]
        omega
      · exact ih tail
    · contradiction

theorem single (bits : Bits) (p : Span) (i : Nat) :
    marked (update bits p) i ↔ marked bits i ∨ covers p i := by
  unfold marked update covers
  split
  · rename_i eq
    simp only [BitVec.getLsbD_or,Bool.or_eq_true,eq,true_and]
  · rename_i ne
    simp [ne]

theorem accumulated (bits : Bits) (ps : List Span) (i : Nat) :
    marked (ps.foldl update bits) i ↔ marked bits i ∨ ∃ p ∈ ps, covers p i := by
  induction ps generalizing bits with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons,ih,single,List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

theorem recorded (bits : Bits) (lo hi i : Nat) :
    marked (write bits lo hi) i ↔ marked bits i ∨ lo ≤ i ∧ i < hi := by
  rw [write,accumulated,exactSpans]

theorem tested (bits : Bits) (p : Span) :
    test bits p ↔ ∀ i, covers p i → marked bits i := by
  rw [test,beq_iff_eq]
  constructor
  · intro eq i hit
    have same := congrArg (fun b : Byte => b.getLsbD (i%8)) eq
    have h := hit.2
    simp only [BitVec.getLsbD_and,h,Bool.and_true,hit.1] at same
    exact same
  · intro ok
    apply BitVec.eq_of_getLsbD_eq
    intro k live
    rw [BitVec.getLsbD_and]
    cases yes : p.mask.getLsbD k with
    | false => exact Bool.and_false _
    | true =>
      have h := ok (p.byte * 8 + k)
      have idx : (p.byte * 8 + k) / 8 = p.byte := by omega
      have rem : (p.byte * 8 + k) % 8 = k := by omega
      simp only [covers,marked,idx,rem,yes,and_self,true_implies] at h
      rw [h]; rfl

theorem ready (bits : Bits) (lo hi : Nat) :
    initialized bits lo hi ↔ ∀ i, lo ≤ i → i < hi → marked bits i := by
  rw [initialized,List.all_eq_true]
  constructor
  · intro ok i l r
    obtain ⟨p,mem,hit⟩ := exactSpans.mpr ⟨l,r⟩
    exact (tested bits p).mp (ok _ mem) i hit
  · intro ok p mem
    apply (tested bits p).mpr
    intro i hit
    obtain ⟨l,r⟩ := exactSpans.mp ⟨p,mem,hit⟩
    exact ok i l r

theorem fresh (i : Nat) : marked empty i = false := by
  simp [marked,empty]

end SoraSwap.CodeC10Bitmap
