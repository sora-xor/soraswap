/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowSelect
import SoraSwap.CodeEscrowTrace
import SoraSwap.CodeEscrowReplay

/-! Compute presence and comparisons from the incoming frame.
The event service separately authenticates and decodes the event fields. -/
namespace SoraSwap.CodeEscrowGuards
open CodeEscrowMachine (Cell Event Path Host answer comparison invoke)
open CodeEscrowSelect (Frame stored select leg)
open CodeEscrowSpec
open CodePolicy (Loaded)

variable {n : Nat}

def account (f : Frame n) : Cell → Option (Fin n)
  | .authority => some f.caller
  | .field 22 => some f.custody
  | .field 26 => f.row.map fun r => r.terms.owner
  | .field 14 => f.row.map fun r => (stored r).1
  | _ => none

def number (f : Frame n) : Cell → Option Int
  | .lit 13 | .lit 25 => some 0
  | .lit 9 => some 1
  | .qty => some f.qty
  | .code => some f.code
  | .expiry => some f.expiry
  | .slot => some f.slot
  | .eventCode => f.eventCode
  | .field 12 => f.row.map fun r => r.terms.expiry
  | .field 11 => f.row.map fun r => (stored r).2
  | .field 16 => f.row.map fun r => r.terms.amount
  | .field 7 => f.row.map fun r => EscrowExecution.Projection.status r.result
  | _ => none

def test (f : Frame n) (op : Nat) (a b : Cell) : Option Bool := do
  if op = 0x5f then
    return decide ((← account f a) = (← account f b))
  let x ← number f a
  let y ← number f b
  match op with
  | 0x1010a => return decide (x = y)
  | 0x1010d => return decide (x ≤ y)
  | 0x1010e | 0x1014e => return decide (y < x)
  | 0x1010f => return decide (y ≤ x)
  | _ => none

def reply (f : Frame n) : Host
  | .event 32 => some f.eventId.isSome
  | .event 33 => some f.eventCode.isSome
  | .lookup (.lit 22) => some true
  | .lookup (.key _ (.encoded 6 .id)) => some f.row.isSome
  | .lookup (.key _ (.encoded 6 .eventId)) => some (f.eventId.isSome && f.row.isSome)
  | .test op a b => test f op a b
  | _ => none

def simple (p : Path) : Host
  | .lookup (.lit i) | .lookup (.key i _) => some (p.present i)
  | .event i => some (p.event i)
  | .test op a b => comparison p op a b
  | _ => none

def complete (p : Path) :=
  (spec p).log.all fun v =>
    answer p v == simple p v && match v with
    | .lookup _ | .test .. | .event _ => (answer p v).isSome
    | _ => true

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem checked : paths.all complete = true := by decide +kernel

def agrees (f : Frame n) (p : Path) : Prop :=
  ∀ v ∈ (spec p).log, answer p v = reply f v

def equal (f : Frame n) (p : Path) (v : Event) := decide (simple p v = reply f v)

private theorem agree {p : Path} {f : Frame n}
    (ok : (spec p).log.all (equal f p) = true) : agrees f p := by
  intro v hit
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked p (exhaustive p)) v hit
  exact (eq_of_beq (Bool.and_eq_true_iff.mp h).1).trans
    (of_decide_eq_true (List.all_eq_true.mp ok v hit))

private theorem isOpen (r : Escrow.Row n) :
    (EscrowExecution.Projection.status r.result : Int) = 1 ↔ r.result.isSome = false := by
  cases h : r.result with
  | none => simp [EscrowExecution.Projection.status]
  | some x => cases x with | mk _ _ out => cases out <;> simp [EscrowExecution.Projection.status]

theorem registration (f : Frame n) : agrees f (.create (CodeEscrowSelect.create f)) := by
  apply agree
  unfold CodeEscrowSelect.create
  cases row : f.row <;> simp only [Option.isSome_none,Option.isSome_some] <;> repeat' split
  all_goals simp [row,spec,create,abort,success,key,signedExpiry,valid,deposit,positive,
    compareAccounts,opened,pay,equal,simple,reply,test,number,account,Path.present,
    Path.timed,Path.leg,comparison,bne,Lean.Grind.beq_eq_decide_eq]
  all_goals grind

set_option maxHeartbeats 5000000 in
theorem exits (f : Frame n) :
    agrees f (CodeEscrowSelect.cancel f) ∧ agrees f (CodeEscrowSelect.refund f) := by
  constructor <;> apply agree
  all_goals
    cases row : f.row <;> simp only [CodeEscrowSelect.cancel,CodeEscrowSelect.refund,row,leg]
    repeat' split
    all_goals simp [row,spec,cancel,maker,refund,deadline,elapsed,expiry,missing,required,start,
      check,identifier,status,abort,success,key,finish,close,positive,compareAccounts,pay,equal,
      simple,reply,test,number,account,Path.present,Path.timed,Path.leg,comparison,bne,
      CodeEscrowMachine.Gap.index,Lean.Grind.beq_eq_decide_eq,isOpen]
    all_goals try simp_all
    all_goals grind

set_option maxHeartbeats 5000000 in
theorem acceptance (f : Frame n) (b : Bool) (code : Int)
    (direct : b = false → code = f.code)
    (triggered : b = true → f.eventId.isSome ∧ f.eventCode = some code) :
    agrees f (CodeEscrowSelect.take f b code) := by
  apply agree
  cases b <;> cases row : f.row <;>
    simp only [CodeEscrowSelect.take,leg] <;>
    repeat' split
  all_goals simp [row,spec,take,live,verified,condition,expiry,missing,required,start,
    check,identifier,status,abort,success,key,finish,close,positive,compareAccounts,pay,
    trigger,triggerId,equal,simple,reply,test,number,account,Path.present,Path.event,
    Path.timed,Path.leg,comparison,bne,CodeEscrowMachine.Gap.index,Lean.Grind.beq_eq_decide_eq,isOpen]
  all_goals try simp_all
  all_goals grind

theorem answers (f : Frame n) : agrees f (select f) := by
  cases act : f.method <;> simp only [select,act]
  case create => exact registration f
  case accept => exact acceptance f false _ (by simp) (by simp)
  case cancel => exact (exits f).1
  case refund => exact (exits f).2
  case trigger =>
    cases found : f.eventId <;> cases code : f.eventCode <;>
      simp only [Option.isNone_none,Option.isNone_some,Bool.false_eq_true,ite_false,ite_true]
    case some.some => exact acceptance f true _ (by simp) (by simp [found,code])
    all_goals
      apply agree
      simp [spec,abort,trigger,triggerId,equal,simple,reply,Path.event,found,code]
  all_goals
    apply agree
    cases row : f.row <;> simp [spec,success,view,key,equal,simple,reply,Path.present,row]

theorem actual {x : Loaded} (ok : CodeEscrowImage.Checked x) (f : Frame n) :
    invoke (CodeEscrowBlocks.load x.file) f.method (reply f) = some (spec (select f)) := by
  have result := CodeEscrowTrace.image ok (select f)
  unfold CodeEscrowMachine.interpret CodeEscrowMachine.execute at result
  rw [CodeEscrowSelect.entry] at result
  exact (CodeEscrowReplay.replay result).2 (answers f)

end SoraSwap.CodeEscrowGuards
