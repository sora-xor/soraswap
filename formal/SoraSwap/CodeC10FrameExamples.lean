/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameReturn

/-! Unaligned stores cross bitmap bytes. A parent store must not be
accepted as initialization of a fresh child's result. -/
namespace SoraSwap.CodeC10FrameExamples
open CodeC10Region (Store table ready memory)
open CodeC10FrameAccess (Frame permit root child)
open CodeC10FrameReturn (active finish handoff)
open CodeC10ControlStep (Bank)

private def base := 0x300000
private def caller : Frame := ⟨⟨base+32,base+64⟩,⟨0,0⟩,⟨16,24⟩,1⟩
private def callee : Frame := ⟨⟨base+16,base+32⟩,⟨base+32,base+40⟩,⟨base+40,base+56⟩,2⟩
private def put (a n : Nat) (v : BitVec 8) : Store := ⟨⟨base+a,base+a+n⟩,fun _ => v⟩
private def old := [put 32 24 0xaa]
private def stores := [put 46 4 0x33,put 49 7 0x22,put 40 8 0x11]
private def regs (addr n sp : Nat) : Bank :=
  fun i => BitVec.ofNat 64 (if i = 10 then base + addr else if i = 11 then n else base + sp)

example :
    CodeC10Bitmap.spans 6 18 = [⟨0,0xc0⟩,⟨1,0xff⟩,⟨2,3⟩] ∧
    CodeC10Bitmap.spans 9 9 = [] ∧ table 1 1 = none ∧ table 8 0 = none ∧
    table 0 8193 = none ∧ table (2^64 - 8) 1 = none := by decide +kernel

example :
    root caller (base+64) = true ∧ child caller callee (base+64) old = true ∧
    child caller callee (base+64) [put 32 7 1] = false ∧
    child caller {callee with results := ⟨base+32,base+48⟩} (base+64) old = false ∧
    child caller {callee with results := ⟨base+56,base+72⟩} (base+64) old = false ∧
    child caller {callee with stack := ⟨base+8,base+24⟩} (base+64) old = false := by decide +kernel

example :
    permit callee [caller] [] callee.args true false = true ∧
    permit callee [caller] [] callee.args false true = false ∧
    permit callee [caller] stores callee.results true false = false ∧
    permit callee [caller] [] callee.results false true = true ∧
    permit callee [caller] [] ⟨base+39,base+41⟩ false true = false ∧
    permit callee [caller] [] ⟨base+56,base+64⟩ true false = false ∧
    permit callee [caller] [] ⟨15,17⟩ true false = false ∧
    permit callee [caller] [] ⟨8,16⟩ true false = true ∧
    permit callee [caller] [] callee.stack true false = false ∧
    permit callee [caller] [put 16 16 1] callee.stack true false = true := by decide +kernel

example :
    active callee [] 0 = false ∧ active callee stores.tail 0 = true ∧
    active callee stores.tail 1 = false ∧ active callee stores 1 = true ∧
    active callee stores 2 = false ∧ finish callee [] (regs 40 2 32) = false ∧
    finish callee stores.tail (regs 40 2 32) = false ∧
    finish callee stores (regs 40 2 32) = true ∧ finish callee stores (regs 48 2 32) = false ∧
    finish callee stores (regs 40 1 32) = false ∧ finish callee stores (regs 40 2 24) = false := by
  decide +kernel

private def received := [handoff callee stores (fun _ => 0xff),put 32 8 0xaa]

example :
    ready caller.stack received callee.results = true ∧
    memory (fun _ => 0) received (base+45) = 0x11 ∧
    memory (fun _ => 0) received (base+49) = 0x33 ∧
    memory (fun _ => 0) received (base+50) = 0x22 ∧
    memory (fun _ => 0) received (base+56) = 0 := by decide +kernel

end SoraSwap.CodeC10FrameExamples
