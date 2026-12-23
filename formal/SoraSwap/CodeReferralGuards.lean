/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralTrace
import SoraSwap.CodeReferralReplay
import SoraSwap.CodeReferralSelect

/-! The host determines all tests and lookup replies from the frame.
Canonical maps allocate all four counters on binding, and a stored
parent refers to an already bound member. -/
namespace SoraSwap.CodeReferralGuards
open CodeReferralMachine (Cell Event Path Host answer comparison invoke)
open CodeReferralSelect (Frame select aligned)
open CodeReferralSpec
open CodePolicy (Loaded)

variable {n m : Nat}

def account (f : Frame n m) : Cell → Option (Fin n)
  | .authority => some f.actor
  | .field (.lit 6) => some f.config.treasury
  | .field (.key 20 (.encoded 9 .member)) => f.row.owner
  | _ => none

def quantity (f : Frame n m) : Cell → Option Nat
  | .threshold => some f.config.threshold
  | .qty => some f.qty
  | .field (.key 17 (.encoded 9 .member)) => some f.row.pending
  | .share .. => some f.portion
  | .rest .. => some f.left
  | _ => none

def test (f : Frame n m) (op : Nat) (a b : Cell) : Option Bool := do
  match op,a,b with
  | 0x5f,.parent,.member => return decide (f.member = f.parent)
  | 0x5f,_,_ => return decide ((← account f a) = (← account f b))
  | 0x1014e,_,.lit 1 => return decide (0 < (← quantity f a))
  | 0x1010f,.direct,.lit 25 => return decide (0 ≤ f.directArg)
  | 0x1010d,.direct,.lit 26 => return decide (f.directArg ≤ 10000)
  | 0x1010f,.upstream,.lit 25 => return decide (0 ≤ f.parentArg)
  | 0x1010d,.upstream,.lit 26 => return decide (f.parentArg ≤ 10000)
  | 0x1010a,.addI .direct .upstream,.lit 26 => return decide (f.directArg + f.parentArg = 10000)
  | 0x1014a,.rounded .qty _,.qty => return decide (aligned f.digits f.qty)
  | 0x1014f,_,.field (.lit 21) => return decide (f.config.threshold ≤ (← quantity f a))
  | _,_,_ => none

def reply (f : Frame n m) : Host
  | .lookup (.lit _) => some true
  | .lookup (.key 20 (.encoded 9 .parent)) => some (f.book f.parent).owner.isSome
  | .lookup (.key 10 (.encoded 9 .member)) => some f.row.parent.isSome
  | .lookup (.key _ (.encoded 9 .member)) => some f.row.owner.isSome
  | .lookup (.key _ (.encoded 9 (.field (.key 10 (.encoded 9 .member))))) =>
    some f.row.parent.isSome
  | .definition (.field (.lit 3)) => some f.found
  | .explicit (.field (.lit 3)) => some f.digits.isSome
  | .test op a b => test f op a b
  | _ => none

def complete (p : Path) :=
  (spec p).log.all fun v => match v with
    | .lookup _ | .test .. | .definition _ | .explicit _ => (answer p v).isSome
    | _ => true

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem checked : paths.all complete = true := by decide +kernel

def agrees (f : Frame n m) (p : Path) : Prop :=
  ∀ v ∈ (spec p).log, answer p v = reply f v

def sameAnswer (f : Frame n m) (p : Path) (v : Event) := decide (answer p v = reply f v)

private theorem agree {p : Path} {f : Frame n m}
    (ok : (spec p).log.all (sameAnswer f p) = true) : agrees f p := by
  exact fun v hit => of_decide_eq_true (List.all_eq_true.mp ok v hit)

theorem constructor (f : Frame n m) :
    agrees f (.init (CodeReferralSelect.setup f)) := by
  apply agree
  unfold CodeReferralSelect.setup
  repeat' split
  all_goals simp [spec,init,validate,installed,positive,abort,success,sameAnswer,
    answer,reply,comparison,test,quantity,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals grind

theorem linked (f : Frame n m) :
    agrees f (.parent (CodeReferralSelect.link f)) := by
  apply agree
  unfold CodeReferralSelect.link
  repeat' split
  all_goals simp [spec,parent,equal,existing,registered,key,reset,abort,success,sameAnswer,
    answer,reply,comparison,test,Path.present,Path.bound,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals grind [Option.isSome_iff_ne_none]

theorem payout (f : Frame n m) :
    agrees f (.claim (CodeReferralSelect.claim f)) := by
  apply agree
  cases found : f.row.owner <;> simp only [CodeReferralSelect.claim,found] <;> repeat' split
  all_goals simp [spec,claim,withdraw,owner,pending,enough,cleared,equal,existing,key,pay,
    positive,value,fixed,abort,success,sameAnswer,answer,reply,comparison,test,account,quantity,
    Path.present,Path.bound,found,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals grind

theorem funding (f : Frame n m) :
    agrees f (.accrue (CodeReferralSelect.accrual f)) := by
  apply agree
  simp only [CodeReferralSelect.accrual,CodeReferralSelect.shares]
  repeat' split
  all_goals try
    generalize ha : decide (0 < f.portion) = a
    generalize hb : decide (0 < f.left) = b
    cases a <;> cases b
  all_goals simp [spec,accrue,deposit,precision,query,rewards,credit,portion,residual,pay,
    existing,key,positive,equal,fixed,value,abort,success,sameAnswer,answer,reply,
    comparison,test,quantity,account,Path.present,Path.bound,Path.linked,Path.mode,
    Path.memberPay,Path.parentPay,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals try simp_all
  all_goals grind [Option.isSome_iff_ne_none]

theorem answers (f : Frame n m) : agrees f (select f) := by
  cases act : f.method <;> simp only [select,act]
  case init => exact constructor f
  case parent => exact linked f
  case claim => exact payout f
  case accrue => exact funding f
  all_goals
    apply agree
    cases a : f.row.owner.isSome <;> cases b : f.row.parent.isSome <;>
      simp [spec,abort,success,registered,reset,existing,key,mirror,fields,value,
        sameAnswer,answer,reply,Path.present,Path.bound,Path.linked,a,b]

theorem actual {x : Loaded} (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    invoke (CodeReferralBlocks.load x.file) f.method (reply f) = some (spec (select f)) := by
  have result := CodeReferralTrace.image ok (select f)
  unfold CodeReferralMachine.interpret CodeReferralMachine.execute at result
  rw [CodeReferralSelect.entry] at result
  exact (CodeReferralReplay.replay result).2 (answers f)

end SoraSwap.CodeReferralGuards
