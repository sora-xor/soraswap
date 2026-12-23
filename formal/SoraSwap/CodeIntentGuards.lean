/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentSelect
import SoraSwap.CodeIntentReplay

/-! Supply answers directly from the frame. Every reached comparison
has checked operands in the trace, including fee and rounding expressions. -/
namespace SoraSwap.CodeIntentGuards
open CodeIntentMachine (Cell Event Path Host answer comparison invoke)
open CodeIntentSelect (Frame stored settlement select leg delivery cost explicit exactAt)
open CodeIntentSpec
open CodePolicy (Loaded)

variable {n : Nat}

def account (f : Frame n) : Cell → Option (Fin n)
  | .authority => some f.caller
  | .vault | .field 15 => some f.custody
  | .treasury | .field 35 => some f.fees
  | .field 10 => f.row.map (·.terms.owner)
  | _ => none

def asset (f : Frame n) : Cell → Option Ledger.Asset
  | .input => some f.asset
  | .output => some f.output
  | .field 2 => f.row.map (·.terms.asset)
  | .field 4 => f.row.map fun r => (stored r).output
  | _ => none

def quantity (f : Frame n) : Cell → Option Nat
  | .qty => some f.qty
  | .minimum => some f.minimum
  | .amountOut => some f.amountOut
  | .field 5 => f.row.map (·.terms.amount)
  | .field 6 => f.row.map fun r => (stored r).minimum
  | .fee .. => f.row.map (cost f.market)
  | .net .. => f.row.map fun r => r.terms.amount - cost f.market r
  | _ => none

def test (f : Frame n) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.output,.input => return decide (f.asset = f.output)
  | 0x5f,_,_ => return decide ((← account f a) = (← account f b))
  | 0x1014e,_,.lit 20 => return decide (0 < (← quantity f a))
  | 0x1010f,.bps,.lit 19 => return decide (0 ≤ f.bps)
  | 0x1010d,.bps,.lit 47 => return decide (f.bps ≤ 10000)
  | 0x1010f,.deadline,.slot => return decide ((f.slot : Int) ≤ f.deadline)
  | 0x1010f,.nonce,.lit 19 => return decide (0 ≤ f.nonce)
  | 0x1010a,.field 9,.lit 12 =>
    return decide (EscrowExecution.Projection.status (← f.row).result = 1)
  | 0x1014f,.amountOut,.field 6 => return decide ((← quantity f b) ≤ f.amountOut)
  | 0x1010d,.slot,.field 8 => return decide (f.slot ≤ (← f.row).terms.expiry)
  | 0x1014a,.rounded .qty _,.qty => return decide (exactAt f.market f.asset f.qty)
  | 0x1014a,.rounded (.field 5) _,.field 5 =>
    let r ← f.row
    return decide (exactAt f.market r.terms.asset r.terms.amount)
  | 0x1014a,.rounded .amountOut _,.amountOut =>
    return decide (exactAt f.market (stored (← f.row)).output f.amountOut)
  | _,_,_ => none

def reply (f : Frame n) : Host
  | .lookup (.lit 15) | .lookup (.lit 35) => some true
  | .lookup (.key 37 (.encoded 1 .id)) => some (f.row.bind settlement).isSome
  | .lookup (.key _ (.encoded 1 .id)) => some f.row.isSome
  | .definition a => (asset f a).map fun i => (f.market i).isSome
  | .explicit a => (asset f a).map (explicit f.market)
  | .test op a b => test f op a b
  | _ => none

def simple (p : Path) : Host
  | .lookup (.lit i) | .lookup (.key i _) => some (p.present i)
  | .definition .input => some (p != .create .missing)
  | .definition (.field 2) => some (p != .fill .missing)
  | .definition (.field 4) => some (p != .fill (.missingOutput p.first))
  | .explicit .input | .explicit (.field 2) => some p.first
  | .explicit (.field 4) => some p.second
  | .test op a b => comparison p op a b
  | _ => none

def complete (p : Path) :=
  (spec p).log.all fun v =>
    answer p v == simple p v && match v with
    | .lookup _ | .test .. | .definition _ | .explicit _ => (answer p v).isSome
    | _ => true

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768
theorem checked : paths.all complete = true := by decide +kernel

def agrees (f : Frame n) (p : Path) : Prop :=
  ∀ v ∈ (spec p).log, answer p v = reply f v

def sameAnswer (f : Frame n) (p : Path) (v : Event) := decide (simple p v = reply f v)

private theorem agree {p : Path} {f : Frame n}
    (ok : (spec p).log.all (sameAnswer f p) = true) : agrees f p := by
  intro v hit
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked p (exhaustive p)) v hit
  exact (eq_of_beq (Bool.and_eq_true_iff.mp h).1).trans
    (of_decide_eq_true (List.all_eq_true.mp ok v hit))

private theorem isOpen (r : Escrow.Row n) :
    EscrowExecution.Projection.status r.result = 1 ↔ r.result.isSome = false := by
  cases h : r.result with
  | none => simp [EscrowExecution.Projection.status]
  | some x => cases x with | mk _ _ out => cases out <;> simp [EscrowExecution.Projection.status]

private theorem found {α : Type} (o : Option α) : o.isSome = true ↔ o ≠ none := by
  cases o <;> simp

theorem registration (f : Frame n) : agrees f (.create (CodeIntentSelect.create f)) := by
  apply agree
  unfold CodeIntentSelect.create
  dsimp only
  repeat' split
  all_goals by_cases owner : f.caller = f.custody
  all_goals simp [owner,spec,create,abort,success,key,distinct,amounts,rates,valid,precision,
    query,move,opened,write,positive,equal,pay,sameAnswer,simple,reply,test,quantity,asset,
    account,Path.present,Path.first,comparison,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals try simp_all [found]
  all_goals grind

theorem cancellation (f : Frame n) : agrees f (CodeIntentSelect.cancel f) := by
  apply agree
  cases row : f.row <;> simp only [CodeIntentSelect.cancel,row,leg] <;> repeat' split
  all_goals simp [row,spec,cancel,maker,reads,status,required,partialRow,abort,success,key,
    move,cancelled,write,positive,equal,pay,sameAnswer,simple,reply,test,quantity,
    account,Path.present,Path.last,comparison,bne,CodeIntentMachine.Gap.index,
    Lean.Grind.beq_eq_decide_eq,isOpen]
  all_goals try simp_all [found]
  all_goals grind

theorem filling (f : Frame n) : agrees f (CodeIntentSelect.fill f) := by
  apply agree
  cases row : f.row
  · simp [CodeIntentSelect.fill,row,spec,partialRow,abort,reads,key,sameAnswer,simple,
      reply,Path.present,CodeIntentMachine.Gap.index]
  rename_i r
  simp only [CodeIntentSelect.fill,row,leg,delivery]
  repeat' split
  all_goals try
    generalize hn : decide (0 < r.terms.amount - cost f.market r) = paid
    cases paid
  all_goals simp [row,spec,fill,settle,deliver,priced,terms,solver,onTime,floorOut,
    reads,status,required,abort,success,key,precision,query,move,filled,write,
    positive,equal,pay,fee,net,sameAnswer,simple,reply,test,quantity,asset,account,
    Path.present,Path.last,Path.first,Path.second,Path.net,Path.delivery,comparison,bne,
    Lean.Grind.beq_eq_decide_eq,isOpen]
  all_goals try simp_all [found]
  all_goals grind

theorem answers (f : Frame n) : agrees f (select f) := by
  cases act : f.method <;> simp only [select,act]
  case create => exact registration f
  case cancel => exact cancellation f
  case fill => exact filling f
  case init =>
    apply agree
    by_cases self : f.custody = f.fees <;>
      simp [spec,success,abort,initWrites,equal,sameAnswer,simple,reply,test,account,
        self,comparison,Lean.Grind.beq_eq_decide_eq,eq_comm]
  all_goals
    apply agree
    simp [spec,success,state,reads,key,sameAnswer,simple,reply,Path.present]

end SoraSwap.CodeIntentGuards
