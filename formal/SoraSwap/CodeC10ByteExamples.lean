/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ByteTrace

/-! Synthetic instruction sections for the strict control projection. The 99
leading bytes are padding, so the first instruction is at byte PC 51 after
the 48-byte header. These examples exercise replay without image admission. -/
namespace SoraSwap.CodeC10ByteExamples
open CodeC10Image (File Root raw)
open CodeC10BytePC (Word index sentinel)
open CodeC10ControlStep (Bank fetchAt tick)
open CodeC10ByteTrace (beginAt bank replay)

private def image (bytes : List UInt8) : File :=
  let little := bytes.foldr (fun b n => b.toNat + 256 * n) 0
  ⟨"test",99 + bytes.length,little <<< (8 * 99),99⟩

private def link (x : Word) : Bank := fun i => if i = 1 then x else 0
private def entry : Root := ⟨"run",8,0⟩
private def nested := image [
  0x04,0x00,0x00,0x4b, -- 51  JALS +4 to 67
  0x00,0x40,0x00,0x48, -- 55  RET
  0xfe,0xff,0x0f,0x46, -- 59  JAL x1,-2 to 51
  0x00,0x40,0x00,0x48, -- 63  RET
  0x00,0x40,0x00,0x48, -- 67  RET
  0xff,0xff,0xff,0x4a] -- 71  JMP -1 to 67

example :
    raw nested 2 = 0x460ffffe ∧ fetchAt nested 59 = some (.jal 1 (-2)) ∧
    beginAt nested entry = ⟨⟨59,[]⟩,[],some 75⟩ ∧ sentinel nested = 75 ∧
    index nested 47 = none ∧ index nested 51 = some 0 ∧ index nested 52 = none ∧
    index nested 71 = some 5 ∧ index nested 75 = none ∧ index nested 79 = none ∧
    tick nested ⟨52,[]⟩ (link 0) = none ∧ tick nested ⟨75,[]⟩ (link 0) = none := by
  decide +kernel

-- Each call supplies its own link for the next instruction. The observed
-- x1 at 67 is deliberately wrong, but the pending link takes precedence.
example :
    replay nested entry [link 0] = some ⟨⟨51,[63]⟩,[59],some 63⟩ ∧
    replay nested entry [link 0,link 0] = some ⟨⟨67,[55,63]⟩,[51,59],some 55⟩ ∧
    replay nested entry [link 0,link 0,link 0] = some ⟨⟨55,[63]⟩,[67,51,59],none⟩ ∧
    tick nested ⟨71,[55]⟩ (link 0) = some (.go ⟨67,[55]⟩ none) := by
  decide +kernel

-- A pop does not restore x1. The second return must supply a fresh matching
-- observation, and the outer return is terminal rather than another frame.
example :
    replay nested entry [link 0,link 0,link 0,link 55] = none ∧
    replay nested entry [link 0,link 0,link 0,link 63] =
      some ⟨⟨63,[]⟩,[55,67,51,59],none⟩ ∧
    tick nested ⟨63,[]⟩ (link 75) = some .returned ∧
    replay nested entry [link 0,link 0,link 0,link 63,link 75] = none ∧
    tick nested ⟨63,[]⟩ (bank (beginAt nested ⟨"direct",12,0⟩) (link 0)) = some .returned := by
  decide +kernel

-- The accepted four-byte window is relative to the prefix residue of three.
example :
    tick nested ⟨67,[55,63]⟩ (link 58) = some (.go ⟨55,[63]⟩ none) ∧
    tick nested ⟨67,[55,63]⟩ (link 54) = none ∧
    tick nested ⟨67,[55,63]⟩ (link 59) = none ∧
    tick nested ⟨67,[55,63]⟩ (link 75) = none ∧
    tick nested ⟨63,[]⟩ (link 78) = some .returned ∧
    tick nested ⟨63,[]⟩ (link 74) = none ∧ tick nested ⟨63,[]⟩ (link 79) = none := by
  decide +kernel

private def services := image [
  0x2c,0x00,0x00,0x60, -- 51  normal service
  0x02,0x00,0x00,0x60, -- 55  abort 2
  0x04,0x00,0x00,0x60, -- 59  abort 4
  0x00,0x00,0x00,0x49, -- 63  HALT
  0x00,0x00,0x00,0xff, -- 67  unknown opcode
  0x01,0x00,0x10,0x46, -- 71  JAL x2,+1
  0x01,0x40,0x00,0x48, -- 75  JALR x0,x1,+1
  0xfe,0xff,0x07,0x46] -- 79  JAL x0,-2

example :
    tick services ⟨51,[63]⟩ (link 0) = some (.go ⟨55,[63]⟩ none) ∧
    tick services ⟨55,[63]⟩ (link 0) = some (.aborted 2) ∧
    tick services ⟨59,[]⟩ (link 0) = some (.aborted 4) ∧
    replay services ⟨"test",0,0⟩ [link 0,link 0] = none := by
  decide +kernel

example :
    fetchAt services 63 = some .halt ∧ tick services ⟨63,[]⟩ (link 83) = none ∧
    fetchAt services 67 = none ∧ tick services ⟨67,[]⟩ (link 83) = none ∧
    fetchAt services 71 = some (.jal 2 1) ∧ tick services ⟨71,[]⟩ (link 83) = none ∧
    tick services ⟨75,[]⟩ (link 83) = none ∧
    tick services ⟨79,[55]⟩ (link 83) = some (.go ⟨71,[55]⟩ none) := by
  decide +kernel

private def branches := image [
  0x00,0x40,0x00,0x48, -- 51  RET
  0xff,0x3f,0x10,0x40, -- 55  BEQ  x2,x0,-1
  0xff,0x3f,0x10,0x41, -- 59  BNE  x2,x0,-1
  0x02,0x00,0x10,0x42, -- 63  BLT  x2,x0,+2
  0x02,0x00,0x10,0x43, -- 67  BGE  x2,x0,+2
  0x02,0x00,0x10,0x44, -- 71  BLTU x2,x0,+2
  0x02,0x00,0x10,0x45, -- 75  BGEU x2,x0,+2
  0x00,0x40,0x00,0x48, -- 79  RET
  0x00,0x40,0x00,0x48] -- 83  RET

-- Even with a nonzero observation for x0, the predicate reads zero.
private def compareZero (x : Word) : Bank := fun i => if i = 2 then x else 1

example :
    tick branches ⟨55,[]⟩ (compareZero 0) = some (.go ⟨51,[]⟩ none) ∧
    tick branches ⟨55,[]⟩ (compareZero 1) = some (.go ⟨59,[]⟩ none) ∧
    tick branches ⟨59,[]⟩ (compareZero 0) = some (.go ⟨63,[]⟩ none) ∧
    tick branches ⟨59,[]⟩ (compareZero 1) = some (.go ⟨55,[]⟩ none) := by
  decide +kernel

example :
    tick branches ⟨63,[]⟩ (compareZero (-1)) = some (.go ⟨71,[]⟩ none) ∧
    tick branches ⟨67,[]⟩ (compareZero (-1)) = some (.go ⟨71,[]⟩ none) ∧
    tick branches ⟨71,[]⟩ (compareZero (-1)) = some (.go ⟨75,[]⟩ none) ∧
    tick branches ⟨75,[]⟩ (compareZero (-1)) = some (.go ⟨83,[]⟩ none) := by
  decide +kernel

end SoraSwap.CodeC10ByteExamples
