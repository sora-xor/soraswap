/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallInspect

/-! Caller-side address provenance. A pointer inside code must be the
start of the entire pointer entry in the calling image, measured after
removing the 48-byte C10 prefix. The binding has a fixed literal index.
The heap ends at the pre-publication allocation cursor. -/
namespace SoraSwap.CodeC10CallOwner
open CodeC10CallInspect (Bounds span permitted)
open CodeC10Image (File)
open CodeC10Region (Region)
open CodeC10MemoryView (Frames)
open CodeC10Literals (count first start finish stop kind payload)
open CodeC10ReturnAccess (Public clear clean)
open CodeC10ArgumentHeap (Cursor)
open CodeC10GuestHistory (Occurrence)
open CodeC10TargetRows (Call)

def indexed (f : File) (i a n : Nat) :=
  i < count f ∧ kind f i = 0 ∧ first f ≤ start f i ∧ start f i = 48+a ∧
    finish f i = 48+a+n ∧ finish f i ≤ stop f ∧ stop f ≤ f.offset ∧ f.offset ≤ f.size

instance (f : File) (i a n : Nat) : Decidable (indexed f i a n) := by
  unfold indexed; infer_instance

def literal (f : File) (a n : Nat) :=
  decide (count f ≤ 65536) &&
    (List.range (count f)).any fun i => start f i == 48+a && decide (indexed f i a n)

def owned (f : File) (h a n : Nat) :=
  decide ((0x100000 ≤ a ∧ a+n ≤ h) ∨ (0x200000 ≤ a ∧ a+n ≤ 0x210000)) ||
    (decide (a+n ≤ f.size-48) && literal f a n)

def Origin (f : File) (h a n : Nat) :=
  (0x100000 ≤ a ∧ a+n ≤ h) ∨ (0x200000 ≤ a ∧ a+n ≤ 0x210000) ∨
    (a+n ≤ f.size-48 ∧ ∃ i, indexed f i a n)

def inspect (zs : List Region) (fs : Frames) (a n : Nat) :=
  decide (39 ≤ n ∧ a+n ≤ 0x210000) && permitted fs a n && clear zs (span a n)

def pointer (f : File) (h : Nat) (zs : List Region) (fs : Frames) (a n : Nat) :=
  inspect zs fs a n && owned f h a n

def Visible (zs : List Region) (fs : Frames) (a n : Nat) :=
  39 ≤ n ∧ a+n ≤ 0x210000 ∧ permitted fs a n ∧ Public zs (span a n)

def Address (f : File) (h : Nat) (zs : List Region) (fs : Frames) (a n : Nat) :=
  Visible zs fs a n ∧ Origin f h a n

def bindingSize (f : File) (c : Call) := 39 + (payload f c.index).length

def descriptors (f : File) (c : Call) (h : Nat) (zs : List Region) (fs : Frames)
    (v : Occurrence) :=
  let d := (v.regs 10).toNat
  let a := (v.regs 11).toNat
  let n := bindingSize f c
  decide (48 ≤ f.size ∧ f.size-48 ≤ 0x100000 ∧ count f ≤ 65536 ∧
    0x100000 ≤ h ∧ h ≤ 0x200000) &&
  pointer f h zs fs d 99 && inspect zs fs a n && decide (indexed f c.index a n)

structure Descriptors (f : File) (c : Call) (h : Nat) (zs : List Region) (fs : Frames)
    (v : Occurrence) : Prop where
  sizes : 48 ≤ f.size ∧ f.size-48 ≤ 0x100000 ∧ count f ≤ 65536 ∧ 0x100000 ≤ h ∧ h ≤ 0x200000
  address : Address f h zs fs (v.regs 10).toNat 99
  binding : Address f h zs fs (v.regs 11).toNat (bindingSize f c)
  exact : indexed f c.index (v.regs 11).toNat (bindingSize f c)

variable {f : File} {a h i n : Nat} {zs : List Region} {fs : Frames} {v : Occurrence} {c : Call}

theorem origin (ok : owned f h a n) : Origin f h a n := by
  simp only [owned,literal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at ok
  rcases ok with (heap|input)|⟨code,_,i,_,_,atIndex⟩
  · exact .inl heap
  · exact .inr (.inl input)
  · exact .inr (.inr ⟨code,i,atIndex⟩)

theorem visible (ok : inspect zs fs a n) : Visible zs fs a n := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,clean ok.2⟩

theorem address (ok : pointer f h zs fs a n) : Address f h zs fs a n := by
  obtain ⟨vis,own⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨visible vis,origin own⟩

theorem checked (ok : descriptors f c h zs fs v) : Descriptors f c h zs fs v := by
  simp only [descriptors,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨limits,addr⟩,read⟩,idx⟩ := ok
  refine ⟨limits,address addr,⟨visible read,.inr (.inr ⟨?_,c.index,idx⟩)⟩,idx⟩
  unfold indexed at idx
  omega

end SoraSwap.CodeC10CallOwner
