/- SPDX-License-Identifier: Apache-2.0 -/
import C10GuestExamples
import SoraSwap.CodeC10PrincipalChecks
import SoraSwap.CodeC10PrincipalLedger

/-! A real compiled cover entry and synthetic host replies. The four
published transfer pointers address separate concrete envelopes. -/
namespace GuestPrincipal
open SoraSwap
open GuestWrite (start root funding unpack)
open CodeC10PrincipalChecks (ctx fixture move stop)
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalBatch (Policy frame)
open CodeC10PrincipalFrame (issue)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestISA (Host set)
open CodeC10WordMemory (store applyStore)
open CodeC10DeliveryPacket (state)
open CodeC10HostFrame (Request)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

-- Keep the helper's comparison handles. At the four publications just
-- before transfer, substitute pointers to actual synthetic wire values.
def answers : Host := fun n id b port => do
  match n,id with
  -- Keep the unpack scratch areas clear of the amount at 0x110000.
  | 3,0x10036 =>
    guard (b 10 = 19529 ∧ b 11 = 0x120000)
    return unpack 0x110100 0x130020
  | 8,0x10036 =>
    guard (b 10 = 24877 ∧ b 11 = 0x120020)
    return unpack 0x110200 0x130030
  | 16,0x10036 =>
    guard (b 10 = 21881 ∧ b 11 = 0x120040)
    return unpack 0x110300 0x130050
  | 9,0xe0 => guard (b 10 = 0x130010); return set 10 0x200100
  | 10,0xe0 => guard (b 10 = 0x130020); return set 10 0x200200
  | 11,0xe0 => guard (b 10 = 0x130030); return set 10 0x200000
  | 12,0xe0 => guard (b 10 = 0x130040); return set 10 0x110000
  | 14,0x2c =>
    guard (CodePublish.frame id b = [0x200100,0x200200,0x200000,0x110000,0])
    return ⟨[],[]⟩
  | _,_ => GuestWrite.answers true n id b port

def guest : Invocation :=
  let j := funding true
  {j with ctx := {j.ctx with host := answers}, mem := applyStore fixture.space.mem (store 0x101000 0x130040)}

def first := guest.calls.bind List.head?

theorem hasTransfer : first.isSome := by decide +kernel
def visit := first.get hasTransfer

theorem single : guest.calls = some [visit] := by
  have one {α : Type} (l : Option (List α)) (v : α)
      (len : l.map List.length = some 1) (head : l.bind List.head? = some v) :
      l = some [v] := by
    match l with
    | some [x] => cases Option.some.inj head; rfl
    | none | some [] | some (_::_::_) => simp at len
  exact one _ _ (by decide +kernel) (Option.some_get _).symm

theorem position : visit.cut = 82 ∧ visit.ordinal = 14 ∧ visit.id = 0x2c := by decide +kernel

def event : Visit := ⟨guest,visit⟩
def mask : Policy := ⟨0x150000,[],[]⟩
def payment : Request 2 := ⟨⟨7,.transfer 0 1 (25*10^26)⟩,none,none⟩

theorem running : (state guest 82).isSome := by decide +kernel
def atTransfer := (state guest 82).get running


def actual := frame event mask atTransfer

theorem registers : CodePublish.frame 0x2c event.window.regs =
    CodePublish.frame 0x2c (move 0).regs := by decide +kernel

theorem publicSlots : CodeC10HostFrame.visible
    (CodeC10PrincipalFrame.decoder ctx actual event.window.regs) 0x2c := by decide +kernel


open CodeC10PrincipalFrame (Frame decoder)
open CodeC10HostFrame (Word Decoder visible decode)
open CodeC10PrincipalValue (interpret)
open CodeC10GuestQueue (Window)

def wire (a : Frame) (w : Word) := do
  let f := a.file
  let h := a.heap
  guard (w ≠ 0 ∧ 48 ≤ f.size ∧ f.size-48 ≤ 0x100000 ∧ 0x100000 ≤ h ∧ h ≤ 0x200000)
  let raw ← CodeC10ArgumentBytes.envelope a.space.mem w.toNat
  guard (CodeC10CallOwner.pointer f h a.target.labels a.space.frames w.toNat raw.length)
  return raw

theorem meaning (a : Frame) (b : CodeC10HostFrame.Bank) (w : Word) :
    (decoder ctx a b).read w = (wire a w).bind (interpret ctx) := by
  simp only [decoder,CodeC10PrincipalValue.read,wire,bind,pure,Option.bind_assoc,Option.bind_some]

end GuestPrincipal
