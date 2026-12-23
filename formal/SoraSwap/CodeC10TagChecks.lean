/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagTree

/-! Synthetic tag transitions. One byte of a spilled word can
be replaced by a public store. The partial spill then cannot be loaded
as a scalar, even when the new public byte is zero. -/
namespace SoraSwap.CodeC10TagChecks
open CodeC10ScrubState (Image)
open CodeC10TagStage (Stage)
open CodeC10TagMachine (Event replay)
open CodeC10BytePC (Word)
open CodeC10Region (Memory)
open CodeC10ScrubIsolation (reuse)

def initial (secret : Word) : Image :=
  ⟨⟨64,48,0x310000⟩,0x310000,fun _ => 7,[],
    ⟨fun i => if i = 5 then secret else if i = 31 then 0x310000 else 0,
      fun i => i == 5,false⟩,true,⟨[],[],[]⟩,none⟩

def arithmetic : List Event :=
  [.constant 3 11,.binary .add 4 3 5,.immediate .xor 4 4 2,.constant 5 8,
   .store 4 31 (-8) 1,.load 0 31 (-8),.load 31 31 (-8)]

def flags (s : Stage) :=
  (s.vm.regs.words 0,s.vm.regs.tags 0,s.vm.regs.words 4,s.vm.regs.tags 4,
   s.vm.regs.words 5,s.vm.regs.tags 5,s.vm.regs.words 31,s.vm.regs.tags 31,
   s.vm.labels,s.writes.map CodeC10ScrubHistory.Edit.hidden)

theorem delivered :
    (replay (initial 1) arithmetic).map flags ==
      some (0,false,14,true,8,false,14,true,[⟨0x30fff8,0x310000⟩],[true]) := by
  decide +kernel

def splitWord : List Event :=
  [.store 5 31 (-8) 1,.publish ⟨⟨0x30fffb,0x30fffc⟩,fun _ => 0⟩ 2]

theorem pieces :
    (replay (initial 99) splitWord).map (fun p => p.vm.labels) =
      some [⟨0x30fff8,0x30fffb⟩,⟨0x30fffc,0x310000⟩] := by
  decide +kernel

def negative : List (List Event) :=
  [[.load 6 5 0],
   [.store 3 5 0 1],
   [.constant 2 0x100000,.store 5 2 0 1],
   [.store 5 31 (-8) 0],
   [.constant 2 0x100000,.receive ⟨⟨0x100000,0x100028⟩,fun _ => 1⟩ 1,.load 5 2 0],
   [.store 5 31 (-8) 1,.publish ⟨⟨0x30fffb,0x30fffc⟩,fun _ => 0⟩ 1],
   splitWord ++ [.load 5 31 (-8)],
   arithmetic ++ [.requirePublic [31]],
   [.binary .mul 32 3 5]]

theorem refused : negative.all (fun es => (replay (initial 42) es).isNone) := by
  decide +kernel

theorem overwritten :
    (replay (initial 23) (splitWord ++ [.constant 5 0,.store 5 31 (-8) 2,.load 6 31 (-8)])).map
      (fun p => (p.vm.labels,p.vm.regs.tags 6,p.vm.regs.words 6)) = some ([],false,0) := by
  decide +kernel

theorem forbidden :
    CodeC10TagOrdinary.admitted 0xfd = false ∧ CodeC10TagOrdinary.admitted 0xf8 = false ∧
    [0x20,0x22,0x23,0x2c,0xa9].all CodeC10TagOrdinary.admitted := by decide +kernel

def cleanup (n : Word) :=
  ((replay (initial n) arithmetic).bind (fun p => CodeC10ScrubState.clean p.vm)).map reuse

theorem isolated (a b : Word) : cleanup a = cleanup b := by
  have same : CodeC10TagIsolation.Same (initial a) (initial b) := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,?_,rfl⟩
    intro i h
    have away : i ≠ 5 := by rintro rfl; exact h ⟨by decide,by decide,rfl⟩
    simp [initial,away]
  have aligned (es : List Event) : CodeC10TagIsolation.Parallel es es := by
    induction es with
    | nil => exact .nil
    | cons e _ ih => exact .cons (.fixed e) ih
  have agree := CodeC10TagIsolation.isolated same (aligned arithmetic)
  unfold cleanup
  generalize replay (initial a) arithmetic = x, replay (initial b) arithmetic = y at *
  cases agree with
  | none => rfl
  | some eq => exact CodeC10ScrubIsolation.isolated eq.same

end SoraSwap.CodeC10TagChecks
