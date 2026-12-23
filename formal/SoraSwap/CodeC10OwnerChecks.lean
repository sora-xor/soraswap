/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerMachine
import SoraSwap.CodeC10FrameChecks

/-! Run the synthetic relay with both root tables in an allocated heap
prefix. The private helper still assembles its result from overlapping
writes. Its one synthetic service also proposes external stores. -/
namespace SoraSwap.CodeC10OwnerChecks
open CodeC10FrameChecks (ctx entry start initial source patched)
open CodeC10Guest (Context)
open CodeC10ControlStep (Bank)
open CodeC10Region (Store)
open CodeC10WordMemory (store load)
open CodeC10OwnerPort (word byte copy guarded)
open CodeC10OwnerMachine (Limits layout execute result)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def regs : Bank := fun i => if i = 12 then 0x100008 else start i
def cfg : Limits := ⟨0x100,16⟩
def owner := layout cfg (ctx true)

def service (extra : List Store) : Context :=
  guarded owner {ctx true with host := fun n id b port => do
    let reply ← (ctx true).host n id b port
    return {reply with stores := reply.stores ++ extra}}

theorem limited (extra : List Store) :
    CodeC10OwnerPort.Limited (layout cfg (service extra)) (service extra) :=
  CodeC10OwnerPort.limited owner _

def forward := [store 0x210008 source,store 0x210018 patched]
def rewind := [store 0x210018 patched,store 0x210008 source]

-- Forward writes may skip bytes. The skipped interval remains unchanged
-- even though the cursor advances past it.
theorem success :
    (result cfg (service forward) entry regs initial 18).map
      (fun w => (w.range,load w.byteAt 0)) = some (⟨0x100008,0x100010⟩,patched) ∧
    (execute cfg (service forward) entry regs initial 18).map (fun s =>
      (s.cursor,load s.guest.space.mem 0x210008,load s.guest.space.mem 0x210010,
        load s.guest.space.mem 0x210018)) =
        some (32,source,0xa5a5a5a5a5a5a5a5,patched) := by
  decide +kernel

-- Allocation and ordinary access bounds are distinct. The image needs
-- all 16 allocated bytes to hold its two root tables at entry.
theorem allocation :
    (execute cfg (service []) entry regs initial 0).isSome ∧
    (execute ⟨0x100,15⟩ (service []) entry regs initial 0).isNone ∧
    (execute ⟨15,16⟩ (service []) entry regs initial 0).isNone ∧
    (execute cfg (service []) entry start initial 0).isNone := by
  decide +kernel

-- After ten steps both frames have loaded the argument. The host replies
-- successfully. The owner rejects the store list before committing the
-- service step, while the frame interpreter alone completes the return.
def refused (extra : List Store) :=
  let g := service extra
  (execute cfg g entry regs initial 10).any (fun s =>
    CodeC10Guest.action g s.guest == some (.service 0xe0) &&
    (CodeC10OwnerPort.respond owner g s.guest (.service 0xe0)).any (fun res =>
      (CodeC10OwnerBatch.check owner s.cursor res.stores).isNone) &&
    (CodeC10OwnerMachine.step owner g s).isNone) &&
    (CodeC10FrameMachine.result g entry regs initial 18).any
      (fun packet => load packet.byteAt 0 == patched)

theorem backward : refused rewind := by decide +kernel

theorem writeDenied :
    refused [store 0 source] ∧
    refused [store 0x200000 source] ∧
    refused [store 0x100100 source] ∧
    refused [store 0x280000 source] := by
  decide +kernel

-- Distinguish an accessible eight-byte word from a bulk read which
-- straddles INPUT and OUTPUT. The individual bytes are both readable.
def ports (s : CodeC10OwnerMachine.Stage) :=
  let p := s.guest.space
  word owner p 0x100000 == some source &&
    word owner p 0x200000 == some 0xa5a5a5a5a5a5a5a5 &&
    (word owner p 0x280000).isNone &&
    CodeC10MemoryPort.fetch p 0x280000 == some 0xa5a5a5a5a5a5a5a5 &&
    byte owner p 0x20ffff == some 0xa5 && byte owner p 0x210000 == some 0xa5 &&
    copy owner p ⟨0x20fffe,0x210000⟩ == some [0xa5,0xa5] &&
    (copy owner p ⟨0x20ffff,0x210001⟩).isNone && (copy owner p ⟨0x280000,0x280001⟩).isNone

theorem reads : (execute cfg (service []) entry regs initial 0).any ports := by
  decide +kernel

-- This probe deliberately asks its supplied byte port for an unmapped
-- byte. Its reply depends on the observation, unlike a Limited host.
def probe : Context :=
  {ctx true with host := fun n id b port => do
    guard (port 0x280000 = some 0xa5)
    (ctx true).host n id b port}

theorem masked :
    (execute cfg probe entry regs initial 10).isSome ∧
    (execute cfg probe entry regs initial 11).isNone ∧
    (CodeC10FrameMachine.result probe entry regs initial 18).map
      (fun packet => load packet.byteAt 0) = some patched := by
  decide +kernel

end SoraSwap.CodeC10OwnerChecks
