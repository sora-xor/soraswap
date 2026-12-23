/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryValue

/-! The completed packet fixes the child's result slots. Resolve its
pointers through the final read port. On the parent side observe the
specific dispatch step, its actual stores and the very next state. -/
namespace SoraSwap.CodeC10DeliveryPacket
open CodeC10DeliverySchema (Kind)
open CodeC10DeliveryValue (capture Captured Words)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10Guest (Context State execute current step reply run action)
open CodeC10GuestIsolation (Same)
open CodeC10GuestISA (Reply)
open CodeC10MemoryPort (ReadPort single fetch Mirrors)
open CodeC10ControlStep (Bank)
open CodeC10Region (Store)
open CodeC10WordMemory (load)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

def state (j : Invocation) (n : Nat) := execute j.ctx j.root j.regs j.mem n
def slots (packet : Store) : Words := fun i => some (load packet.byteAt (8*i))

def collect (p : Profile) (k : Invocation) (ks : List Kind) := do
  let out ← k.done
  guard (out.range.stop = out.range.start + 8*ks.length)
  let port ← (state k k.steps).map (fun (s : State) => single s.space)
  capture p port (slots out) 0 ks

structure Boundary where
  before : Bank
  stores : List Store
  after : Bank
  port : ReadPort
  read : Words

def boundary (s : State) (r : Reply) (u : State) : Boundary :=
  ⟨current s,r.stores,current u,single u.space,fetch u.space⟩

def transfer (j : Invocation) (v : Occurrence) := do
  let s ← state j v.cut
  guard (action j.ctx s = some (CodeC10GuestISA.Action.service 0xa9))
  let r ← reply j.ctx s (CodeC10GuestISA.Action.service 0xa9)
  let u ← step j.ctx s
  return boundary s r u

variable {j k : Invocation} {i : Nat} {p : Profile} {ks : List Kind} {xs : List Bytes}
  {v : Occurrence} {b : Boundary}

def Completed (p : Profile) (k : Invocation) (ks : List Kind) (xs : List Bytes) :=
  ∃ out u, k.done = some out ∧ out.range.stop = out.range.start + 8*ks.length ∧
    state k k.steps = some u ∧ Captured p (single u.space) (slots out) 0 ks xs

theorem completed (ok : collect p k ks = some xs) : Completed p k ks xs := by
  simp only [collect,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨out,done,_,len,_,port,h⟩ := ok
  obtain ⟨u,atEnd,rfl⟩ := Option.map_eq_some_iff.mp port
  simp [guard] at len
  exact ⟨out,u,done,len,atEnd,CodeC10DeliveryValue.captured h⟩

theorem advance (c : Context) (n : Nat) (s : State) :
    run c (n+1) s = (run c n s).bind (step c) := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    conv => lhs; rw [run]
    conv => rhs; rw [run,Option.bind_assoc]
    exact congrArg (Option.bind (step c s)) (funext ih)

def Taken (j : Invocation) (v : Occurrence) (b : Boundary) :=
  ∃ s r u, state j v.cut = some s ∧ action j.ctx s = some (CodeC10GuestISA.Action.service 0xa9) ∧
    reply j.ctx s (CodeC10GuestISA.Action.service 0xa9) = some r ∧ step j.ctx s = some u ∧
    state j (v.cut+1) = some u ∧ b = boundary s r u

theorem taken (ok : transfer j v = some b) : Taken j v b := by
  simp only [transfer,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨s,ran,_,id,r,host,u,next,rfl⟩ := ok
  simp [guard] at id
  refine ⟨s,r,u,ran,id,host,next,?_,rfl⟩
  obtain ⟨d,ready,cut⟩ := Option.bind_eq_some_iff.mp ran
  exact Option.bind_eq_some_iff.mpr ⟨d,ready,by rw [advance,cut]; exact next⟩

theorem states (same : Same j k) (n : Nat) :
    Mirrors CodeC10GuestPrivacy.Same (state j n) (state k n) := by
  intro s ok
  cases same with
  | @replace m h =>
    obtain ⟨d,ready,go⟩ := Option.bind_eq_some_iff.mp ok
    have rel := CodeC10GuestPrivacy.start (c := j.ctx) (r := j.root) (b := j.regs) (h d ready)
    obtain ⟨u,ran,eq⟩ := CodeC10GuestPrivacy.follows rel s go
    exact ⟨u,Option.bind_eq_some_iff.mpr ⟨d,ready,ran⟩,eq⟩

theorem ports (same : Same j k) (n : Nat) :
    (state j n).map (fun s => single s.space) = (state k n).map (fun s => single s.space) :=
  CodeC10GuestPrivacy.project (states same n) (states same.symm n)
    (fun _ _ eq => CodeC10MemoryPort.views eq.space)

theorem collection (same : Same j k) : collect p j ks = collect p k ks := by
  have endAt : j.steps = k.steps := by cases same; rfl
  have eq := ports same j.steps
  rw [endAt] at eq
  unfold collect
  rw [endAt,(CodeC10GuestIsolation.outputs same).1,eq]

theorem mirrored (same : Same j k) : Mirrors Eq (transfer j v) (transfer k v) := by
  intro b ok
  have ctx : k.ctx = j.ctx := by cases same; rfl
  simp only [transfer,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,ctx] at ok ⊢
  obtain ⟨s,ran,h,id,r,host,u,next,rfl⟩ := ok
  obtain ⟨t,other,rel⟩ := states same v.cut s ran
  obtain ⟨z,done,post⟩ := CodeC10GuestPrivacy.lockstep rel u next
  rw [CodeC10GuestPrivacy.actions rel] at id
  rw [CodeC10GuestPrivacy.responses rel] at host
  refine ⟨_,⟨t,other,h,id,r,host,z,done,rfl⟩,?_⟩
  rw [boundary,boundary,CodeC10GuestPrivacy.bank rel,CodeC10GuestPrivacy.bank post,
    CodeC10MemoryPort.views post.space,CodeC10MemoryPort.loads post.space]

theorem unchanged (same : Same j k) : transfer j v = transfer k v := by
  simpa using CodeC10GuestPrivacy.project (obs := id) (mirrored (v := v) same)
    (mirrored same.symm) (fun _ _ eq => eq)

end SoraSwap.CodeC10DeliveryPacket
