/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10CallAdmission

/-! The pool quote uses three pointer occurrences and an inline flag.
Two positions reuse one quantity, the integer is in INPUT and the
binding is an exact indexed code literal. All bytes are synthetic. -/
namespace SoraSwap.CodeC10CallChecks
open CodeC10GuestHistory (Occurrence)
open CodeC10ChildSchema (poolQuote)
open CodeC10MemoryPort (Space)
open CodeC10Region (Region)
open CodeC10ArgumentHeap (copy)
open CodeC10CallAdmission (check)
open CodeC10ReturnAccess (Target)
open CodeC10BytePC (Word)
open CodeC10CallInspect (probe)
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 512

def address := "012345678901234567890123456789012345678901234567890123456789"
def binding := PointerEnvelope.wrap 9 [49,50,51]
def file : CodeImage.File :=
  ⟨"fixture",162,(1 <<< (8*100)) + (42 <<< (8*108)) + (24 <<< (8*112)) +
    (NoritoChecksum.read binding <<< (8*120)),162⟩
def call : CodeC10TargetRows.Call :=
  ⟨⟨0,0,"dlmm.dlmm_pool.quote_exact_in"⟩,0,12,4,0,1,0,"quote_exact_in",0⟩
def frame : CodeC10FrameAccess.Frame :=
  ⟨⟨0x30ff00,0x310000⟩,⟨0,0⟩,⟨0x100040,0x100048⟩,1⟩

def qty : NumericScalar.Scalar := ⟨.quantity,25,0⟩
def num : NumericScalar.Scalar := ⟨.integer,1,0⟩
def tape : CodeC10ChildCapture.Tape := ⟨[qty,num,qty],some true⟩
def caller : CodeC10ControlStep.Bank
  | 10 => 0x101000
  | 11 => 72
  | 12 => 0x100000
  | 13 => 4
  | 14 => 0x100020
  | 15 => 1
  | _ => 0
def visit : Occurrence := ⟨0,0xa9,⟨⟨0,[]⟩,[],none⟩,caller,0⟩

def parent : Space :=
  let desc := copy (copy (fun _ => 0) 72 binding) 0x101000
    (PointerEnvelope.wrap 6 (ClientEcho.utf8 address))
  let m := copy (copy desc 0x110000 (NumericFrame.envelope qty)) 0x200080
    (NumericFrame.envelope num)
  ⟨[CodeC10MemoryView.fresh frame],
    CodeC10ArgumentWords.write m 0x100000 [0x110000,0x200080,0x110000,1]⟩

def labels (xs : List Region) : Target := ⟨0x310000,xs,[]⟩
def ceiling := 0x110000 + (NumericFrame.envelope qty).length
def test (a : Nat) := check file call poolQuote visit ceiling (labels [⟨a,a+1⟩]) parent

theorem allowed :
    check file call poolQuote visit ceiling (labels []) parent = some tape := by decide +kernel

theorem marked :
    test 0x10001f = none ∧ test 0x100010 = none ∧ test (ceiling-1) = none ∧
    test 0x200080 = none ∧ test (0x101000+98) = none ∧ test 113 = none ∧
    test 0x100027 = none ∧ test 9 = none ∧ test ceiling = some tape := by decide +kernel

theorem overrun :
    check file call poolQuote visit (ceiling-1) (labels []) parent = none ∧
    check file call poolQuote visit ceiling {labels [] with tags := [13]} parent = none ∧
    check file call poolQuote visit ceiling {labels [] with tags := [15]} parent = none :=
  by decide +kernel

theorem literals :
    CodeC10CallOwner.literal file 72 42 ∧
    CodeC10CallOwner.literal file 73 41 = false ∧
    CodeC10CallOwner.literal file 72 41 = false := by decide +kernel

-- A public pointer can still reference private data beyond its first word.
def seen (a z : Nat) :=
  probe ⟨114,0x310000⟩ [⟨z,z+1⟩] parent a

theorem probes :
    seen 0x101000 (0x101000+98) = false ∧ seen 0x101000 (0x101000+99) ∧
    seen 0x20fff9 0x20ffff = false ∧ seen 0x20fffa 0x20ffff ∧
    seen 0x100040 0x100040 ∧ seen 0x30ff00 0x30ff01 ∧
    seen 0x1fff00 0x1fff18 = false ∧ seen (2^64-4) 0 := by decide +kernel

theorem admission :
    CodeC10CallAdmission.Accepted file call poolQuote visit ceiling (labels [⟨ceiling,ceiling+1⟩])
      parent tape :=
  CodeC10CallAdmission.accepted (by decide +kernel)

theorem privateChange (p : Space)
    (same : CodeC10CallInspect.Outside [⟨ceiling,ceiling+1⟩] parent p) :
    CodeC10ChildRequest.extract file 0x310000 call address poolQuote 1 caller
      (CodeC10MemoryPort.single p) (CodeC10MemoryPort.fetch p) = some tape := by
  have ok := (admission.privateBytes p same).2 address 1
  change CodeC10ChildRequest.extract file 0x310000 call address poolQuote 1 visit.regs
    (CodeC10MemoryPort.single p) (CodeC10MemoryPort.fetch p) = some tape
  refine (ok.symm.trans ?_)
  decide +kernel

end SoraSwap.CodeC10CallChecks
