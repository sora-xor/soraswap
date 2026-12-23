/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryTree
import SoraSwap.CodeC10ReturnGas

/-! A host snapshot supplies allocated bounds, validated code literal
starts and effective private byte ranges at the child return and at
publication in the parent. All inspected addresses come from the
actual completed packet and caller registers. -/
namespace SoraSwap.CodeC10ReturnAccess
open CodeC10Region (Region Store overlaps inside)
open CodeC10ArgumentHeap (Cursor)
open CodeC10BytePC (Word)
open CodeC10GuestHistory (Occurrence)
open CodeC10WordMemory (load)
open NoritoChecksum (Bytes)

structure Source where
  heap : Nat
  code : Nat
  literals : List Nat
  labels : List Region

structure Target where
  stackTop : Nat
  labels : List Region
  tags : List Nat

def clear (labels : List Region) (r : Region) :=
  labels.all fun zone => !overlaps zone r

def Public (labels : List Region) (r : Region) :=
  ∀ i, inside r i → ∀ zone ∈ labels, inside zone i = false

def owned (s : Source) (r : Region) :=
  (r.stop ≤ s.code ∧ r.start ∈ s.literals) ∨
  (0x100000 ≤ r.start ∧ r.stop ≤ s.heap) ∨
  (0x200000 ≤ r.start ∧ r.stop ≤ 0x210000)

instance (s : Source) (r : Region) : Decidable (owned s r) := by unfold owned; infer_instance

def result (v : Occurrence) (n : Nat) : Region :=
  let a := (v.regs 14).toNat
  ⟨a,a+8*n⟩

def envelope (packet : Store) (i : Nat) (x : Bytes) : Region :=
  let a := (load packet.byteAt (8*i)).toNat
  ⟨a,a+x.length⟩

def slots (s : Source) (packet : Store) (n : Nat) :=
  let r := packet.range
  decide (0 < n ∧ n ≤ 8 ∧ r.start % 8 = 0 ∧ r.stop = r.start + 8*n ∧
    0x100000 ≤ r.start ∧ r.stop ≤ s.heap ∧ s.heap ≤ 0x200000 ∧ s.code ≤ 0x100000) &&
    clear s.labels r

def writable (t : Target) (c : Cursor) (v : Occurrence) (n : Nat) :=
  let r := result v n
  decide (r.start % 8 = 0 ∧ r.stop < 2^64 ∧ (v.regs 15).toNat = n ∧
    ((0x100000 ≤ r.start ∧ r.stop ≤ c.heap) ∨ (0x300000 ≤ r.start ∧ r.stop ≤ t.stackTop))) &&
    clear t.labels r

def pointers (s : Source) (packet : Store) : Nat → List Bytes → Bool
  | _,[] => true
  | i,x::xs =>
    let r := envelope packet i x
    decide (39 ≤ x.length ∧ owned s r) && clear s.labels r && pointers s packet (i+1) xs

def publicInputs (t : Target) :=
  t.tags.all fun i => decide (i < 10 ∨ 15 < i)

def check (s : Source) (t : Target) (c : Cursor) (v : Occurrence)
    (packet : Store) (xs : List Bytes) :=
  slots s packet xs.length && writable t c v xs.length && pointers s packet 0 xs && publicInputs t

structure Checked (s : Source) (t : Target) (c : Cursor) (v : Occurrence)
    (packet : Store) (xs : List Bytes) : Prop where
  registers : ∀ i, 10 ≤ i → i ≤ 15 → i ∉ t.tags
  width : 0 < xs.length ∧ xs.length ≤ 8 ∧ (v.regs 15).toNat = xs.length
  table : packet.range.start % 8 = 0 ∧ packet.range.stop = packet.range.start + 8*xs.length ∧
    0x100000 ≤ packet.range.start ∧ packet.range.stop ≤ s.heap ∧ s.heap ≤ 0x200000
  readable : Public s.labels packet.range
  destination : let r := result v xs.length
    r.start % 8 = 0 ∧ r.stop < 2^64 ∧
    ((0x100000 ≤ r.start ∧ r.stop ≤ c.heap) ∨ (0x300000 ≤ r.start ∧ r.stop ≤ t.stackTop)) ∧
    Public t.labels r
  occurrence : ∀ (i : Nat) x, xs[i]? = some x →
    let r := envelope packet i x
    39 ≤ x.length ∧ owned s r ∧ r.stop ≤ 0x210000 ∧ Public s.labels r

variable {s : Source} {t : Target} {c : Cursor} {v : Occurrence}
  {packet : Store} {xs : List Bytes}

theorem clean {labels : List Region} {r : Region} (ok : clear labels r) : Public labels r := by
  intro i hit zone mem
  have disjoint := List.all_eq_true.mp ok zone mem
  simp [overlaps] at disjoint
  simp [inside] at hit ⊢
  omega

theorem each {a i : Nat} {x : Bytes} (ok : pointers s packet a xs) (atIndex : xs[i]? = some x) :
    let r := envelope packet (a+i) x
    39 ≤ x.length ∧ owned s r ∧ Public s.labels r := by
  induction xs generalizing a i with
  | nil => simp at atIndex
  | cons y ys ih =>
    simp only [pointers,Bool.and_eq_true,decide_eq_true_eq] at ok
    cases i with
    | zero =>
      cases Option.some.inj atIndex
      exact ⟨ok.1.1.1,ok.1.1.2,clean ok.1.2⟩
    | succ i =>
      have e := ih ok.2 (i := i) atIndex
      rw [show a+1+i = a+i.succ by omega] at e
      exact e

theorem checked (ok : check s t c v packet xs) : Checked s t c v packet xs := by
  simp only [check,slots,writable,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨lo,hi,align,len,start,last,heap,code⟩,read⟩,⟨pos,endAt,arity,space⟩,write⟩,ps⟩,inputs⟩ := ok
  have tags : ∀ i, 10 ≤ i → i ≤ 15 → i ∉ t.tags := by
    intro i low high mem
    have side := of_decide_eq_true (List.all_eq_true.mp inputs i mem)
    omega
  refine ⟨tags,⟨lo,hi,arity⟩,⟨align,len,start,last,heap⟩,clean read,⟨pos,endAt,space,clean write⟩,?_⟩
  intro i x hit r
  have one := each ps hit
  rw [Nat.zero_add] at one
  obtain ⟨small,own,visible⟩ := one
  refine ⟨small,own,?_,visible⟩
  change owned s r at own
  unfold owned at own
  omega

/-- Every captured byte is unchanged by replacing data confined to
the final private ranges. This is a local observation at return time. -/
theorem insensitive (ok : Checked s t c v packet xs) {l h : CodeC10Region.Memory}
    (same : ∀ i, (∀ zone ∈ s.labels, inside zone i = false) → l i = h i) :
    CodeC10Region.EqualOn packet.range l h ∧
      ∀ (i : Nat) x, xs[i]? = some x → CodeC10Region.EqualOn (envelope packet i x) l h :=
  ⟨fun i hit => same i (ok.readable i hit),
   fun i x atIndex k hit => same k ((ok.occurrence i x atIndex).2.2.2 k hit)⟩

end SoraSwap.CodeC10ReturnAccess
