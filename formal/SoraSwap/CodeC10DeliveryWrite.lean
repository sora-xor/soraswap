/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryPacket

/-! Recompute the caller allocations from its pre-publication cursors.
The service must initialize every result byte and each new envelope.
Read actual pointers and values back through the caller's ports. -/
namespace SoraSwap.CodeC10DeliveryWrite
open CodeC10DeliverySchema (Kind)
open CodeC10DeliveryPacket (Boundary)
open CodeC10DeliveryValue (capture Captured Words)
open CodeC10ArgumentHeap (Cursor Output Valid scatter Packed packed Owned)
open CodeC10BytePC (Word)
open CodeC10Region (Store Region contains inside ready Written)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

def result (b : Boundary) (count : Nat) : Region :=
  let a := (b.before 14).toNat
  ⟨a,a+8*count⟩

def block (w : Word) (bs : Bytes) : Region := ⟨w.toNat,w.toNat + bs.length⟩

def regions (b : Boundary) (ws : List Word) (xs : List Bytes) :=
  result b xs.length :: List.zipWith block ws xs

def scope (writes : List Store) (rs : List Region) :=
  (writes.all fun w => rs.any fun r => contains r w.range) &&
    (rs.all fun r => ready r writes r)

def read (b : Boundary) : Words := fun i => b.read ((b.before 14).toNat + 8*i)

def reserved (c : Cursor) (r : Region) :=
  (0x100000 ≤ r.start ∧ r.stop ≤ c.heap) ∨ 0x300000 ≤ r.start

instance (c : Cursor) (r : Region) : Decidable (reserved c r) := by
  unfold reserved; infer_instance

def check (p : Profile) (c : Cursor) (b : Boundary) (ks : List Kind) (xs : List Bytes) := do
  guard (Valid c ∧ reserved c (result b xs.length) ∧ (b.before 15).toNat = xs.length)
  let o ← scatter c (fun _ => 0) xs
  guard ((List.range 32).all fun i => b.before i == b.after i)
  guard (scope b.stores (regions b o.words xs))
  guard ((List.range xs.length).all fun i => read b i == o.words[i]?)
  guard (capture p b.port (read b) 0 ks = some xs)
  return o

def Confined (ws : List Store) (rs : List Region) :=
  (∀ w ∈ ws, ∃ r ∈ rs, contains r w.range) ∧
    ∀ r ∈ rs, ∀ i, inside r i → Written r ws i

structure Published (p : Profile) (c : Cursor) (b : Boundary)
    (ks : List Kind) (xs : List Bytes) (o : Output) : Prop where
  initial : Valid c
  table : reserved c (result b xs.length)
  width : (b.before 15).toNat = xs.length
  allocated : scatter c (fun _ => 0) xs = some o
  layout : Packed c (fun _ => 0) xs o
  registers : ∀ i, i < 32 → b.before i = b.after i
  stores : Confined b.stores (regions b o.words xs)
  positions : ∀ i, i < xs.length → read b i = o.words[i]?
  values : Captured p b.port (read b) 0 ks xs

variable {p : Profile} {c : Cursor} {b : Boundary} {ks : List Kind} {xs : List Bytes}
  {o : Output} {ws : List Store} {rs : List Region}

theorem confined (ok : scope ws rs) : Confined ws rs := by
  simp only [scope,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at ok
  exact ⟨ok.1,fun r h => (CodeC10Region.complete (z := r) (r := r)
    (by simp [contains])).mp (ok.2 r h)⟩

theorem published (ok : check p c b ks xs = some o) : Published p c b ks xs o := by
  simp only [check,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,h,y,alloc,_,regs,_,writes,_,slots,_,seen,rfl⟩ := ok
  simp [guard] at h regs writes slots seen
  exact ⟨h.1,h.2.1,h.2.2,alloc,packed h.1 alloc,regs,confined writes,slots,
    CodeC10DeliveryValue.captured seen⟩

end SoraSwap.CodeC10DeliveryWrite
