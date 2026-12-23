/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnAccess
import SoraSwap.CodeC10GuestDisclosure
import SoraSwap.StateCell

/-! Read one quantity through the actual returned pointer table of
a completed invocation. Check accessibility of the table and pointed
envelope under the supplied final memory policy. -/
namespace SoraSwap.CodeC10HubReturn
open CodeC10ReturnAccess (Source slots pointers Public owned envelope)
open CodeC10GuestCalls (Invocation)
open CodeC10Region (Store Memory)
open CodeC10Guest (State execute)
open CodeC10ArgumentBytes (slice)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)
open StateCell (Codec)

def address (w : Store) := (CodeC10WordMemory.load w.byteAt 0).toNat

def value (c : Codec) (s : Source) (w : Store) (m : Memory) : Option Nat := do
  guard (slots s w 1)
  let raw ← CodeC10ArgumentBytes.envelope m (address w)
  guard (pointers s w 0 [raw])
  let .quantity q ← StateRecord.atom c.profile c.network .quantity raw | none
  return q

def result (c : Codec) (s : Source) (j : Invocation) := do
  let w ← j.done
  let u ← execute j.ctx j.root j.regs j.mem j.steps
  value c s w u.space.mem

structure Output (c : Codec) (s : Source) (w : Store) (m : Memory) (q : Nat)
    (raw : Bytes) : Prop where
  aligned : w.range.start % 8 = 0
  width : w.range.stop = w.range.start + 8
  table : 0x100000 ≤ w.range.start ∧ w.range.stop ≤ s.heap ∧ s.heap ≤ 0x200000
  readable : Public s.labels w.range
  length : 39 ≤ raw.length ∧ raw.length ≤ 336
  accessible : owned s (envelope w 0 raw) ∧ Public s.labels (envelope w 0 raw)
  bytes : slice m (address w) raw.length = raw
  decoded : StateRecord.atom c.profile c.network .quantity raw = some (.quantity q)
  exact : MixedAtom.Verified c.profile c.network (.quantity q) raw

variable {c : Codec} {s : Source} {w : Store} {m : Memory} {j : Invocation} {q : Nat}

theorem read (ok : value c s w m = some q) : ∃ raw, Output c s w m q raw := by
  unfold value at ok
  simp only [bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨_,table,raw,hit,_,allowed,v,decoded,test⟩ := ok
  cases v <;> try contradiction
  cases Option.some.inj test
  simp [guard] at table allowed
  have ptr := CodeC10ReturnAccess.each (xs := [raw]) (i := 0) (x := raw) allowed rfl
  have data := CodeC10ArgumentBytes.checked.mp hit
  simp only [slots,Bool.and_eq_true,decide_eq_true_eq] at table
  obtain ⟨⟨_,_,aligned,width,base,room,heap,_⟩,clear⟩ := table
  exact ⟨raw,aligned,width,⟨base,room,heap⟩,CodeC10ReturnAccess.clean clear,⟨ptr.1,data.1⟩,
    ptr.2,data.2.1,decoded,(StateRecord.typed decoded).2⟩

def Returned (c : Codec) (s : Source) (j : Invocation) (q : Nat) :=
  ∃ w u raw, j.done = some w ∧ execute j.ctx j.root j.regs j.mem j.steps = some u ∧
    Output c s w u.space.mem q raw

theorem returned (ok : result c s j = some q) : Returned c s j q := by
  simp only [result,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨w,table,u,final,actual⟩ := ok
  obtain ⟨raw,out⟩ := read actual
  exact ⟨w,u,raw,table,final,out⟩

end SoraSwap.CodeC10HubReturn
