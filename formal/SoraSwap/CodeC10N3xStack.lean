/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xBody

/-!
Compose argument setup, call, stack allocation, return stores, register
restoration and the caller's result copies. The same 64-bit addresses
are used for both frames. Quantity handles are arbitrary machine words.
-/
namespace SoraSwap.CodeC10N3xStack
open CodeC10Memory (Word State ptr aligned put exec run setReg)
open CodeC10N3xABI (Checked saved regs setup prologue epilogue copy)
open CodeC10N3xAmounts (frameSize callPC method)
open CodeC10N3xBody (frame span fixed Keeps)
open CodeQuoteCalls (Order)

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def link (origin : Word) (o : Order) := ptr origin (4*(callPC o+1))

def enter (o : Order) (origin : Word) (s : State) :=
  run (setReg (run s (setup o)) 1 (link origin o)) (prologue o)

def caller (o : Order) (b : Word) := ptr b (frameSize o)
def table (o : Order) (b : Word) := ptr (caller o b) o.output

def argument : Order → State → Nat → Word
  | .burn,s,_ => s.mem (ptr (s.reg 31) 24)
  | .mint,s,0 => s.reg 24
  | .mint,s,1 => s.reg 23
  | .mint,s,_ => s.reg 9

def input (s : State) (k : Nat) := s.reg (if k = 0 then 24 else if k = 1 then 23 else 9)

def savedCell (o : Order) (k : Nat) := saved o + 8*k

def Parked (o : Order) (b origin : Word) (s t : State) :=
  t.mem (ptr b 0) = link origin o ∧ t.mem (ptr b 16) = table o b ∧
    ∀ k r, regs[k]? = some r → t.mem (ptr b (savedCell o k)) = s.reg r

variable {s t u : State} {b origin : Word} {o : Order}

theorem addAligned (h : aligned b = true) (w : Word) (hw : aligned w = true) :
    aligned (b+w) = true := by
  simp only [aligned,beq_iff_eq,BitVec.toNat_add] at *
  omega

theorem start (h : s.reg 31 = caller o b) (valid : s.valid = true) (base : aligned b = true) :
    let m := enter o origin s
    m.reg 31 = b ∧ m.valid = true ∧ m.mem (ptr b 0) = link origin o ∧
    m.mem (ptr b 16) = table o b := by
  unfold caller at h
  cases o <;> simp +ground [enter,setup,prologue,CodeC10N3xABI.save,regs,run,exec,
    setReg,put,table,caller,h,valid,ptr,frameSize,CodeC10N3xAmounts.target,
    CodeC10Authority.frame,Order.output,saved,BitVec.add_assoc,BitVec.add_right_inj]
  all_goals repeat' first | constructor | exact base | exact addAligned base _ (by decide)

def parked (o : Order) (b : Word) (s : State) :=
  (List.range 10).map fun k => s.mem (ptr b (savedCell o k))

theorem savedAll (h : s.reg 31 = caller o b) :
    parked o b (enter o origin s) = regs.map s.reg := by
  unfold caller at h
  cases o <;> simp +ground [parked,enter,setup,prologue,CodeC10N3xABI.save,regs,run,exec,
    setReg,put,h,ptr,frameSize,CodeC10N3xAmounts.target,CodeC10Authority.frame,savedCell,saved,
    BitVec.add_assoc,BitVec.add_right_inj]

def arguments (o : Order) (t : State) := (List.range o.count).map (input t)

theorem supplied (h : s.reg 31 = caller o b) :
    arguments o (enter o origin s) = (List.range o.count).map (argument o s) := by
  unfold caller at h
  cases o <;> simp +ground [arguments,input,argument,enter,setup,prologue,CodeC10N3xABI.save,
    regs,run,exec,setReg,put,h,ptr,frameSize,CodeC10N3xAmounts.target,CodeC10Authority.frame,
    saved,BitVec.add_assoc,BitVec.add_right_inj]

theorem enterFrame (h : s.reg 31 = caller o b) (valid : s.valid = true) (base : aligned b = true)
    (room : b.toNat + span o ≤ 2^64) :
    frame o b (enter o origin s) ∧ Parked o b origin s (enter o origin s) := by
  obtain ⟨sp,clean,pc,out⟩ := start (origin := origin) h valid base
  refine ⟨⟨sp,clean,base,room⟩,pc,out,fun k r atK => ?_⟩
  have inside : k < 10 := List.getElem?_eq_some_iff.mp atK |>.choose
  have eq := congrArg (fun xs => xs[k]?) (savedAll (origin := origin) h)
  simpa [parked,List.getElem?_map,atK,List.getElem?_range,inside] using eq

theorem fixedCells (o : Order) :
    fixed o 0 ∧ fixed o 16 ∧ (List.range 10).all (fun k => decide (fixed o (savedCell o k))) = true := by
  cases o <;> decide +kernel

theorem Parked.keep (park : Parked o b origin s t) (stable : Keeps o b t u) :
    Parked o b origin s u := by
  obtain ⟨pc,out,regs⟩ := fixedCells o
  refine ⟨(stable 0 pc).trans park.1,(stable 16 out).trans park.2.1,fun k r loc => ?_⟩
  have inside : k < 10 := List.getElem?_eq_some_iff.mp loc |>.choose
  exact (stable _ (of_decide_eq_true (List.all_eq_true.mp regs k
    (List.mem_range.mpr inside)))).trans (park.2.2 k r loc)

end SoraSwap.CodeC10N3xStack
