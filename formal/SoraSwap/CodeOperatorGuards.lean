/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorReplay
import SoraSwap.CodeOperatorSelect

/-! Compute host replies from the frame without foreknowledge of the
branch. Service rows are canonical and have complete terms. -/
namespace SoraSwap.CodeOperatorGuards
open CodeOperatorMachine (Cell Event Path Host answer comparison)
open CodeOperatorSelect (Frame select tick recorded)
open CodeOperatorSpec
open CodePolicy (Loaded)

variable {n : Nat}

def account (f : Frame n) : Cell → Option (Fin n)
  | .authority => some f.actor
  | .field (.key 12 _) => f.row.map fun r => r.terms.owner
  | .field (.key 6 _) => f.row.map fun r => r.terms.feeVault
  | .field (.key 14 _) => f.row.map fun r => r.terms.bondVault
  | _ => none

def test (f : Frame n) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,_,_ => return decide ((← account f a) = (← account f b))
  | 0x1014e,.minimum,.lit 1 => return decide (0 < f.terms.minimum)
  | 0x1014e,.qty,.lit 1 => return decide (0 < f.qty)
  | 0x1014e,.field (.key 9 _),.lit 1 => return decide (0 < (← f.row).funds.fees)
  | 0x1014e,.field (.key 29 _),.lit 1 => return decide (0 < (← f.row).funds.pending)
  | 0x1014e,.lit 1,.lit 1 => return false
  | 0x1014f,.addQ (.field (.key 15 _)) .qty,.field (.key 16 _) =>
    let r ← f.row
    return decide (r.funds.bonded + f.qty ≥ r.terms.minimum)
  | 0x1014f,.field (.key 15 _),.field (.key 16 _) =>
    let r ← f.row
    return decide (r.funds.bonded ≥ r.terms.minimum)
  | 0x1012c,.field (.key 20 _),.lit 22 => return (← f.row).funds.healthy
  | 0x1010a,.field (.key 17 _),.lit 18 => return !(← f.row).funds.jailed
  | 0x1010e,.slot,.field (.key 25 _) => return decide (f.slot > (← f.row).last)
  | 0x1010d,.slot,.now => return decide (f.slot ≤ f.now)
  | 0x1012c,.health,.lit 23 => return decide (f.health ≥ 0)
  | 0x1012a,.health,.lit 26 => return decide (f.health ≤ 10000 * 10^28)
  | 0x10129,.health,.lit 22 => return decide (f.health < 5000 * 10^28)
  | 0x1014d,.qty,.field (.key 15 _) => return decide (f.qty ≤ (← f.row).funds.bonded)
  | 0x1014a,.rounded .qty _,.qty => return decide (f.qty / tick f.digits * tick f.digits = f.qty)
  | 0x1014c,.subQ (.field (.key 15 _)) .qty,.field (.key 16 _) =>
    let r ← f.row
    return decide (r.funds.bonded - f.qty < r.terms.minimum)
  | 0x1010f,.delay,.lit 24 => return decide (f.slot ≥ 1)
  | 0x1010d,.delay,.lit 35 => return decide (f.slot ≤ 1000000)
  | 0x1010f,.now,.field (.key 31 _) => return decide (f.now ≥ (← f.row).funds.due)
  | _,_,_ => none

def reply (f : Frame n) : Host
  | .lookup (.key 34 (.lit 33)) => some f.delay.isSome
  | .lookup (.key 29 _) | .lookup (.key 31 _) => some f.previous
  | .lookup (.key _ _) => some f.row.isSome
  | .definition (.field (.key 13 _)) => some f.found
  | .explicit (.field (.key 13 _)) => some f.digits.isSome
  | .test op a b => test f op a b
  | _ => none

def complete (p : Path) :=
  (spec p).log.all fun v => match v with
    | .lookup _ | .test .. | .definition _ | .explicit _ => (answer p v).isSome
    | _ => true

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000

theorem checked : paths.all complete = true := by decide +kernel

def agrees (f : Frame n) (p : Path) : Prop :=
  ∀ v ∈ (spec p).log, answer p v = reply f v

def sameAnswer (f : Frame n) (p : Path) (v : Event) := decide (answer p v = reply f v)

private theorem agree {p : Path} {f : Frame n}
    (ok : (spec p).log.all (sameAnswer f p) = true) : agrees f p := by
  exact fun v hit => of_decide_eq_true (List.all_eq_true.mp ok v hit)

theorem registerReplies (f : Frame n) :
    agrees f (.register (CodeOperatorSelect.registration f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.registration,row]
  all_goals repeat' split
  all_goals simp [spec,register,minimum,installed,jail,flag,positive,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem delayReplies (f : Frame n) :
    agrees f (.delay (CodeOperatorSelect.delay f)) := by
  apply agree
  unfold CodeOperatorSelect.delay
  all_goals repeat' split
  all_goals simp [spec,delay,delayTests,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals try omega
  all_goals grind

theorem accrueReplies (f : Frame n) :
    agrees f (.accrue (CodeOperatorSelect.accrual f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.accrual,row]
  all_goals repeat' split
  all_goals simp [spec,accrue,charge,available,equal,pay,positive,value,account,Path.self,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem bondReplies (f : Frame n) :
    agrees f (.bond (CodeOperatorSelect.bond f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.bond,row]
  all_goals repeat' split
  all_goals simp [spec,bond,deposit,available,increase,bonded,checkHealth,jail,flag,Path.self,Path.wrong,own,equal,positive,pay,account,value,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem claimReplies (f : Frame n) :
    agrees f (.claim (CodeOperatorSelect.claim f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.claim,row]
  all_goals repeat' split
  all_goals simp [spec,claim,cash,fees,unlocked,available,Path.self,Path.wrong,own,equal,positive,pay,account,value,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem heartbeatReplies (f : Frame n) :
    agrees f (.heartbeat (CodeOperatorSelect.heartbeat f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.heartbeat,row]
  all_goals repeat' split
  all_goals simp [spec,heartbeat,pulse,upper,lower,current,recent,eligible,jail,flag,Path.wrong,own,equal,account,value,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem withdrawReplies (f : Frame n) :
    agrees f (.withdraw (CodeOperatorSelect.withdraw f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.withdraw,row]
  all_goals repeat' split
  all_goals simp [spec,withdraw,clear,released,pending,waiting,Path.previous,Path.self,Path.wrong,own,equal,positive,pay,account,value,Frame.previous,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind [recorded]

theorem requestReplies (f : Frame n) :
    agrees f (.request (CodeOperatorSelect.request f)) := by
  apply agree
  cases row : f.row <;> simp only [CodeOperatorSelect.request,row]
  all_goals repeat' split
  all_goals simp [spec,request,precision,enough,query,places,reserve,remaining,waiting,waitSlots,jail,flag,Path.previous,Path.configured,Path.mode,Path.wrong,Path.jail,own,equal,positive,account,value,Frame.previous,CodeOperatorSpec.set,success,abort,sameAnswer,
    answer,reply,comparison,test,bne,Lean.Grind.beq_eq_decide_eq,CodeOperatorSpec.get,key,Path.present,Path.bound,row]
  all_goals try omega
  all_goals grind

theorem answers (f : Frame n) : agrees f (select f) := by
  cases act : f.method <;> simp only [select,act]
  case register => exact registerReplies f
  case delay => exact delayReplies f
  case accrue => exact accrueReplies f
  case bond => exact bondReplies f
  case claim => exact claimReplies f
  case heartbeat => exact heartbeatReplies f
  case withdraw => exact withdrawReplies f
  case request => exact requestReplies f
  all_goals
    apply agree
    cases a : f.row.isSome <;> cases b : f.previous <;> cases c : f.delay.isSome <;>
      simp [spec,success,CodeOperatorSpec.get,key,answer,reply,sameAnswer,Path.present,Path.bound,
        Path.previous,Path.configured,a,b,c]

end SoraSwap.CodeOperatorGuards
