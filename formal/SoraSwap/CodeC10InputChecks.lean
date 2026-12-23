/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputTree
import SoraSwap.CodeC10InputBudget
import SoraSwap.CodeC10PriceDebit

/-! Exercise the complete private input projection with synthetic records.
The ADDI instruction replaces a tagged pointer with the public index 1. -/
namespace SoraSwap.CodeC10InputChecks
open CodeC10ScrubState (Image)
open CodeC10InputTransport (Packet retain)
open CodeC10InputRecord (encode)
open CodeC10InputReplay (execute Capture)
open CodeC10InputSteps (Command Output)
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option Elab.async false

def origin : Image :=
  ⟨⟨0x100000,0x50000,0x700000⟩,0x700000,fun _ => 7,[],
    ⟨fun _ => 0,fun _ => false,false⟩,true,⟨[],[],[]⟩,none⟩

def sample (rs : Packet) (gas : Nat) (path : List Command) : Capture :=
  ⟨⟨"example",0,0,0⟩,origin,rs,0x10000,gas,path⟩

def pair : Packet := [encode ⟨.integer,1,0⟩,encode ⟨.integer,-1,0⟩]
def first : Command := ⟨.input 0x600000fd 1,CodeC10PriceDebit.scall⟩
def reset : Command := ⟨.data 0x20500001 0,1⟩
def second : Command := ⟨.input 0x600000fd 2,CodeC10PriceDebit.scall⟩

theorem encoding :
    first.op = .input (CodeC10Word.encode (.syscall 0xfd)) 1 ∧
    reset.op = .data (CodeC10Word.encode (.immediate 0x20 10 0 1)) 0 ∧
    second.op = .input (CodeC10Word.encode (.syscall 0xfd)) 2 := by
  exact ⟨rfl,rfl,rfl⟩

def result (o : Output) :=
  let s := o.final.stage.vm
  (o.final.cursor,o.final.gas,s.regs.words 10,s.regs.tags 10,s.labels,
    s.mem 0x110054,s.mem 0x1100ac)

theorem two :
    (execute (sample pair 4107 [first,reset,second])).map result ==
      some (0x100b0,0,0x110058,true,[⟨0x110000,0x110054⟩,⟨0x110058,0x1100ac⟩],7,7) := by
  decide +kernel

theorem minimum (gas : Nat) :
    (execute (sample pair gas [first,reset,second])).isSome ↔ 4107 ≤ gas ∧ gas < 2^64 := by
  have yes : (execute (sample pair 4107 [first,reset,second])).isSome := by decide +kernel
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp yes
  have bound := CodeC10InputBudget.threshold (gas := gas) ok
  have same : CodeC10InputBudget.budget (sample pair 4107 [first,reset,second]) gas =
      sample pair gas [first,reset,second] := rfl
  have quote : CodeC10InputSteps.amount (sample pair 4107 [first,reset,second]).path = 4107 := by
    decide +kernel
  rw [same,quote] at bound
  exact bound

/- The external HALT is free and counts as the fourth cycle. -/
theorem withPadding (gas bound : Nat) :
    (CodeC10InputBudget.finish (sample pair gas [first,reset,second]) 4 bound).isSome ↔
      4107 + (bound-4) ≤ gas ∧ gas < 2^64 := by
  obtain ⟨_,ok⟩ := Option.isSome_iff_exists.mp ((minimum 4107).mpr (by decide))
  have h := CodeC10InputBudget.total (gas := gas) ok 4 bound
  have same : CodeC10InputBudget.budget (sample pair 4107 [first,reset,second]) gas =
      sample pair gas [first,reset,second] := rfl
  have quote : CodeC10InputSteps.amount (sample pair 4107 [first,reset,second]).path = 4107 := by
    decide +kernel
  rw [same,quote] at h
  exact h

theorem paddingShortfall :
    (execute (sample pair 4118 [first,reset,second])).isSome ∧
    (CodeC10InputBudget.finish (sample pair 4118 [first,reset,second]) 4 16).isSome = false ∧
    (CodeC10InputBudget.finish (sample pair 4119 [first,reset,second]) 4 16).isSome := by
  exact ⟨(minimum _).mpr (by decide),Bool.eq_false_iff.mpr
    (mt (withPadding _ _).mp (by decide)),(withPadding _ _).mpr (by decide)⟩

def negative : List Capture :=
  [sample pair 4107 [first,second],sample pair 4106 [first,reset,second],
   sample pair 2053 [⟨.input 0x600000fd 0,CodeC10PriceDebit.scall⟩],sample pair 4107 [first,reset,first],
   sample pair 2053 [⟨.input 0x600000fc 1,CodeC10PriceDebit.scall⟩],sample [] 2053 [first],
   sample [encode ⟨.integer,1,0⟩ ++ [0]] 2053 [first],
   sample [encode ⟨.decimal,1,0⟩] 2053 [first],
   sample [encode ⟨.integer,1,0⟩] 4107 [first,reset,second],
   {sample pair 2053 [first] with cursor := 0x4ffb0},
   {sample pair 2053 [first] with cursor := 0x10001},
   sample pair (2^64) [first]]

theorem refused : negative.all (fun a => (execute a).isNone) := by decide +kernel

theorem limits : retain (List.replicate 64 (List.replicate 512 0)) ∧
    retain (List.replicate 65 []) = false ∧ retain [List.replicate 513 0] = false := by
  decide +kernel

theorem delayed : (execute (sample [encode ⟨.integer,1,0⟩,[]] 2053 [first])).isSome := by
  decide +kernel

end SoraSwap.CodeC10InputChecks
