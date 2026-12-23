/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xStack

/-!
The epilogue writes each machine word to its designated output address
before restoring registers. The caller then copies all six redemption
words or all four mint words. Payloads may be equal or unrelated.
-/
namespace SoraSwap.CodeC10N3xTable
open CodeC10Memory (Word State ptr aligned run put exec setReg)
open CodeC10N3xABI (epilogue regs restore saved write copy)
open CodeC10N3xAmounts (frameSize method)
open CodeC10N3xBody (frame)
open CodeC10N3xStack (link caller table Parked savedCell addAligned)
open CodeQuoteCalls (Order)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def localWord : Order → State → Nat → Word
  | .burn,t,0 => t.reg 7
  | .burn,t,1 => t.reg 5
  | .burn,t,2 => t.reg 22
  | .burn,t,3 => t.reg 6
  | .burn,t,4 => t.reg 4
  | .burn,t,_ => t.reg 20
  | .mint,t,0 => t.reg 18
  | .mint,t,k => t.mem (ptr (t.reg 31) (16+8*k))

def copied : Order → State → Nat → Word
  | .burn,t,k => t.reg (9-k)
  | .mint,t,k => t.mem (ptr (t.reg 31) (24+8*k))

def output (o : Order) (b : Word) (u : State) (k : Nat) :=
  u.mem (ptr (table o b) (8*k))

def words (o : Order) (f : Nat → Word) := (List.range o.size).map f

variable {o : Order} {s t u : State} {b origin : Word}

theorem atSlot {l r : Nat → Word} (eq : words o l = words o r) {k : Nat} (lt : k < o.size) :
    l k = r k := by
  have read := congrArg (fun xs => xs[k]?) eq
  simpa [words,List.getElem?_map,List.getElem?_range,lt] using read

theorem returned (p : Parked o b origin s t) (state : frame o b t) :
    let u := run t (epilogue o)
    u.reg 31 = caller o b ∧ u.reg 1 = link origin o ∧ u.reg 10 = table o b ∧
      u.reg 11 = BitVec.ofNat 64 o.size ∧ u.valid = true ∧
      words o (output o b u) = words o (localWord o t) := by
  obtain ⟨pc,out,_⟩ := p
  obtain ⟨sp,valid,base,_⟩ := state
  cases o <;>
    simp +ground [table,caller,ptr,BitVec.add_assoc] at pc out <;>
    simp +ground [run,exec,setReg,put,epilogue,restore,regs,write,saved,pc,out,sp,valid,
      table,caller,ptr,BitVec.add_assoc,BitVec.add_right_inj,words,output,localWord]
  all_goals repeat' first | apply And.intro | exact base | exact addAligned base _ (by decide)

theorem copies (sp : u.reg 31 = caller o b) (valid : u.valid = true) (base : aligned b = true) :
    let final := run u (copy o)
    final.valid = true ∧ final.reg 31 = caller o b ∧
      words o (copied o final) = words o (output o b u) ∧
      words o (output o b final) = words o (output o b u) := by
  unfold caller at sp
  cases o <;> simp +ground [run,exec,setReg,put,copy,sp,valid,table,caller,ptr,
    BitVec.add_assoc,BitVec.add_right_inj,words,output,copied]
  all_goals repeat' first | apply And.intro | exact base | exact addAligned base _ (by decide)

theorem restored (p : Parked o b origin s t) (state : frame o b t) :
    let u := run t (epilogue o)
    regs.map u.reg = regs.map s.reg ∧
      (run u (copy o)).reg (method o).reg = s.reg (method o).reg := by
  obtain ⟨_,out,park⟩ := p
  have r2 := park 0 2 rfl
  have r3 := park 1 3 rfl
  have r4 := park 2 4 rfl
  have r5 := park 3 5 rfl
  have r6 := park 4 6 rfl
  have r7 := park 5 7 rfl
  have r8 := park 6 8 rfl
  have r9 := park 7 9 rfl
  have r23 := park 8 23 rfl
  have r24 := park 9 24 rfl
  cases o <;>
    simp +ground [savedCell,table,caller,ptr,BitVec.add_assoc] at out r2 r3 r4 r5 r6 r7 r8 r9 r23 r24 <;>
    simp +ground [run,exec,setReg,put,epilogue,restore,regs,write,saved,copy,out,state.1,
      ptr,BitVec.add_assoc,BitVec.add_right_inj,r2,r3,r4,r5,r6,r7,r8,r9,r23,r24]

end SoraSwap.CodeC10N3xTable
