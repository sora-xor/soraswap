/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildLaunch

/-! Synthetic nested DLMM requests. Two parent arguments alias one
quantity. The child gets two copies and a separate inline Boolean. -/
namespace SoraSwap.CodeC10ChildChecks
open CodeC10ChildSchema (empty trade poolQuote quoteInput plan)
open CodeC10ChildCapture (Tape capture)
open CodeC10ChildInstall (install restored)
open CodeC10ChildRequest (Destination equalBytes extract)
open CodeC10ChildLaunch (charge enter Received received started)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentHeap (fresh copy Output)
open CodeC10ArgumentStart (memory bank input)
open CodeC10BytePC (Word)
open CodeC10MemoryPort (ReadPort Space single fetch)
open CodeC10FrameAccess (Frame root)
open CodeC10ControlStep (Bank)
open NumericScalar (Scalar)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

private def qty : Scalar := ⟨.quantity,25,0⟩
private def direction : Scalar := ⟨.integer,1,0⟩
private def qtyRow := NumericFrame.envelope qty
private def intRow := NumericFrame.envelope direction
private def old : CodeC10Region.Memory := fun _ => 0xa5
private def regs : Bank := fun _ => 77
private def atoms := copy (copy old 0x110000 qtyRow) 0x110080 intRow
private def port : ReadPort := fun i => some (atoms i)

private def table (flag : Word) : Nat → Option Word
  | 0x100000 | 0x100010 => some 0x110000
  | 0x100008 => some 0x110080
  | 0x100018 => some flag
  | _ => none

private def tape : Tape := ⟨[qty,direction,qty],some true⟩

example : plan "dlmm.dlmm_pool.quote_exact_in" = some poolQuote ∧
    poolQuote.width = 4 ∧ quoteInput.width = 3 ∧ plan "unknown" = none := by decide +kernel

private theorem captured : capture poolQuote port (table 1) 0x100000 = some tape := by
  decide +kernel

-- Aligned INPUT starts advance by 88 bytes. The exact end follows
-- the third quantity, without an extra allocation for the fourth word.
private def placed : Output :=
  ⟨⟨0x100000,0x200105⟩,
    copy (copy (copy old 0x200000 qtyRow) 0x200058 intRow) 0x2000b0 qtyRow,
    [0x200000,0x200058,0x2000b0,1]⟩

private theorem installed : install fresh old tape 1 = some placed := by rfl

example : (capture poolQuote port (table 1) 0x100000).bind
    (fun t => install fresh old t 1) = some placed := by
  rw [captured]
  exact installed

private def child := bank placed 1 regs

example : child 10 = 0x100000 ∧ child 11 = 4 ∧ child 12 = 0x100020 ∧ child 13 = 1 ∧
    child 14 = 77 ∧ CodeC10WordMemory.load (memory placed) 0x100018 = 1 ∧
    memory placed 0x100020 = 0xa5 ∧ memory placed 0x200105 = 0xa5 := by decide +kernel

example : restored child (memory placed) 0 = some qty ∧
    restored child (memory placed) 1 = some direction ∧
    restored child (memory placed) 2 = some qty := by decide +kernel

private theorem fee : charge tape 1 = 454 := by decide +kernel

example : qtyRow.length = 85 ∧ intRow.length = 84 ∧
    charge {tape with flag := none} 1 = 414 ∧ charge ⟨[],none⟩ 1 = 40 := by decide +kernel

-- A missing high length byte is rejected even though a zero would
-- reconstruct precisely the expected quantity.
private def missing : ReadPort := fun i => if i = 0x110003 then none else port i

example : port 0x110003 = some 0 ∧ equalBytes port 0x110000 qtyRow ∧
    ¬ equalBytes missing 0x110000 qtyRow ∧
    capture poolQuote missing (table 1) 0x100000 = none := by decide +kernel

-- The router takes three pointers. Only the pool also reads a flag.
example : capture quoteInput port (table 2) 0x100000 = some {tape with flag := none} ∧
    capture poolQuote port (table 0) 0x100000 = some {tape with flag := some false} ∧
    capture poolQuote port (table 2) 0x100000 = none ∧
    capture poolQuote port (fun i => if i = 0x100018 then none else table 1 i) 0x100000 = none ∧
    capture poolQuote port (fun i => if i = 0x100008 then none else table 1 i) 0x100000 = none := by
  decide +kernel

-- The second trade argument has quantity type.
example : capture trade port (table 1) 0x100000 = none ∧
    capture trade port (fun i => if i = 0x100008 then some 0x110000 else table 1 i)
      0x100000 = some ⟨[qty,qty],none⟩ := by decide +kernel

example : (install fresh old {tape with flag := some false} 1).map
    (fun o => (o.cursor,o.words)) = some (placed.cursor,[0x200000,0x200058,0x2000b0,0]) := by
  decide +kernel

-- Translate all four words along with the base to isolate alignment
-- and HEAP bounds from failures due to missing table entries.
example : capture poolQuote port (fun i => table 1 (i-1)) 0x100001 = none ∧
    capture poolQuote port (fun i => table 1 (i-0xfffe0)) 0x1fffe0 = some tape ∧
    capture poolQuote port (fun i => table 1 (i-0xfffe8)) 0x1fffe8 = none ∧
    capture poolQuote port (fun i => table 1 (i+0x100000)) 0 = none := by decide +kernel

private def blank : Tape := ⟨[],none⟩

example : capture empty port (table 1) 0 = some blank ∧
    capture empty port (table 1) 0x100000 = none ∧
    (install fresh old blank 1).map (fun o => (bank o 1 regs 10,bank o 1 regs 11,
      bank o 1 regs 12,bank o 1 regs 13)) = some (0,0,0x100000,1) := by decide +kernel

example : (install fresh old tape 0).isNone ∧ (install fresh old tape 8193).isNone ∧
    (install ⟨0x1fffd8,0x200000⟩ old tape 1).isSome ∧
    (install ⟨0x1fffe0,0x200000⟩ old tape 1).isNone := by decide +kernel

-- Minimal synthetic literal directory for extract alone. Its sole
-- descriptor starts at byte 112 and refers to a 42-byte envelope at
-- file offset 120, hence VM offset 72 after the 48-byte header.
private def address := "012345678901234567890123456789012345678901234567890123456789"
private def binding := PointerEnvelope.wrap 9 [49,50,51]
private def file : CodeImage.File :=
  ⟨"fixture",162,(1 <<< (8*100)) + (42 <<< (8*108)) + (24 <<< (8*112)) +
    (NoritoChecksum.read binding <<< (8*120)),162⟩
private def call : CodeC10TargetRows.Call :=
  ⟨⟨0,0,"dlmm.dlmm_pool.quote_exact_in"⟩,0,12,4,0,1,0,"quote_exact_in",0⟩
private def frame : Frame := ⟨⟨0x30ff00,0x310000⟩,⟨0,0⟩,⟨0x100040,0x100048⟩,1⟩
private def parent (f : Frame) : Space :=
  let bound := copy (copy atoms 72 binding) 0x101000
    (PointerEnvelope.wrap 6 (ClientEcho.utf8 address))
  ⟨[CodeC10MemoryView.fresh f],
    CodeC10ArgumentWords.write bound 0x100000 [0x110000,0x110080,0x110000,1]⟩
private def requestPort := single (parent frame)

private def caller (width result : Word) : Bank
  | 10 => 0x101000
  | 11 => 72
  | 12 => 0x100000
  | 13 => width
  | 14 => result
  | 15 => 1
  | i => regs i

example : Destination (caller 4 0x1ffff8) 1 0x310000 ∧
    Destination (caller 4 0x30fff8) 1 0x310000 ∧
    ¬ Destination (caller 4 0x1ffff8) 2 0x310000 ∧
    ¬ Destination (caller 4 0x100021) 1 0x310000 ∧
    ¬ Destination (caller 4 0x200000) 1 0x310000 ∧
    ¬ Destination (caller 4 0x310000) 1 0x310000 := by decide +kernel

private def request (width : Word) (p : ReadPort) :=
  extract file 0x310000 call address poolQuote 1 (caller width 0x100020) p (fetch (parent frame))

private theorem extracted : request 4 requestPort = some tape := by decide +kernel

example : root frame 0x310000 = true ∧
    request 3 requestPort = none ∧ request 5 requestPort = none ∧
    request 4 (fun i => if i = 72 then none else requestPort i) = none ∧
    request 4 (fun i => if i = 0x101007 then some 0 else requestPort i) = none := by
  decide +kernel

-- The external quantity becomes unreadable when the caller reserves
-- its first eight bytes as the caller's own result slot.
private def reserved : Frame := {frame with results := ⟨0x110000,0x110008⟩}

example : root reserved 0x310000 = true ∧
    fetch (parent reserved) 0x100000 = some 0x110000 ∧
    single (parent reserved) 0x110000 = none ∧
    extract file 0x310000 call address poolQuote 1 (caller 4 0x100020)
      (single (parent reserved)) (fetch (parent reserved)) = none := by decide +kernel

-- Vary the gas on the same fresh child. Actual directory and frame
-- readiness is an explicit hypothesis on the successful branch.
private def seed (e : Seed) (gas : Nat) : Seed :=
  {e with ctx := {e.ctx with gas := gas}, cursor := fresh, regs := regs, mem := old}

example (e : Seed) : (request 4 requestPort).bind (enter (seed e 453) 1) = none := by
  rw [extracted]
  change enter (seed e 453) 1 tape = none
  simp [enter,seed,guard,fee,show (failure : Option Unit) = none from rfl]

example (e : Seed) (f : Frame)
    (ready : CodeC10Guest.setup (seed e 454).ctx e.root child = some f) :
    ∃ k, (request 4 requestPort).bind (enter (seed e 454) 1) = some k ∧
      Received k poolQuote 1 tape := by
  rw [extracted]
  let k := input placed 1 regs e.source (seed e 454).ctx e.root e.steps
  have ok : enter (seed e 454) 1 tape = some k := by
    simp only [child,seed] at ready
    simp [enter,seed,guard,fee,installed,input,ready,k]
  exact ⟨k,ok,received (started ok) (CodeC10ChildCapture.exact captured).toTyped⟩

end SoraSwap.CodeC10ChildChecks
