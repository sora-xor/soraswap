/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowCommit
import SoraSwap.EscrowJournal

/-! Decode the transfer and return quantity independently of the
journal. The single committed row suffices to reconstruct both. -/
namespace SoraSwap.CodeEscrowJournal
open CodeEscrowSelect (Frame input base stored)
open CodeEscrowDecode (Proposal preview closing)
open CodeEscrowPlan (plan opening take release cancel refund)
open CodeEscrowCommit (execute proposal post Local)
open EscrowExecution (Call Context Result)
open Escrow (Config State Row)
open EscrowJournal (record booked leg)
open CodePolicy (Loaded)

variable {n : Nat}

def returned (r : Row n) :=
  if r.result.isSome then some r.terms.amount else none

def Correct (c : Config n) (p : Proposal n) :=
  p.op.toList = booked c p.row.terms p.row.result ∧ p.result = returned p.row

def Typed (c : Config n) (f : Frame n) :=
  f.custody = c.custody ∧
  ∀ r, f.row = some r → EscrowExecution.Projection.venue r.terms.kind = .escrow

variable {x : Loaded} {c : Config n} {ctx : Context n} {s : State n}
  {i : Nat} {op : Call n} {p : Proposal n} {f : Frame n} {out : Result n}

set_option maxHeartbeats 1000000

theorem correct (typed : Typed c f) (success : plan f = some p) : Correct c p := by
  obtain ⟨vault,valid⟩ := typed
  cases row : f.row with
  | none =>
    cases m : f.method <;> cases event : f.eventCode <;>
      simp [plan,m,event,opening,take,cancel,refund,row] at success
    all_goals obtain ⟨_,rfl⟩ := success
    all_goals simp [Correct,booked,returned,leg,vault] <;> grind
  | some r =>
    have kind := valid _ row
    cases k : r.terms.kind <;> simp [EscrowExecution.Projection.venue,k] at kind
    cases m : f.method <;> cases event : f.eventCode <;>
      simp only [plan,m,event,opening,take,cancel,refund,release,row,Option.bind_some,Option.bind_none,
        Option.isNone_some,Bool.false_eq_true,false_and,ite_false] at success
    all_goals repeat' first | contradiction | split at success
    all_goals cases success
    all_goals simp [Correct,closing,booked,returned,leg,vault,k,stored] <;> grind

theorem typed (localRow : Local s i) (got : input c ctx s i op = some f)
    (key : f.subject = i) : Typed c f := by
  cases op <;> simp [input] at got
  all_goals subst f
  all_goals simp only [base] at key ⊢
  all_goals simp [Typed,key]
  all_goals exact localRow

theorem recorded (ok : CodeEscrowImage.Checked x) (localRow : Local s i)
    (ran : execute x.file c ctx s i op = some out) :
    ∃ f p, input c ctx s i op = some f ∧ f.subject = i ∧ preview x.file f = some p ∧
      proposal x.file c ctx s i op = some p ∧ out.state.book i = some p.row ∧
      p.op.toList = record c out.state i ∧ p.result = returned p.row ∧
      Ledger.run ctx.auth s.ledger p.op.toList = some out.state.ledger := by
  obtain ⟨_,f,p,seen,key,planOK,pre,eff,saved,_⟩ := CodeEscrowCommit.applied ran
  have good := correct (typed localRow seen key) ((CodeEscrowPlan.proposed ok f).symm.trans planOK)
  have update : out.state.book i = some p.row := by
    rw [saved]
    simp [Escrow.write]
  refine ⟨f,p,seen,key,planOK,pre,update,by rw [record,update]; exact good.1,good.2,?_⟩
  cases paid : p.op <;> simp [CodeEscrowCommit.effect,paid] at eff <;>
    simp [Ledger.run,eff]

end SoraSwap.CodeEscrowJournal
