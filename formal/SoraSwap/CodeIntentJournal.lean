/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentCommit

/-! Reconstruct the actual ordered transfers from the surviving row.
The payload is assembled by the image interpreter and decoded independently. -/
namespace SoraSwap.CodeIntentJournal
open CodeIntentSelect (Frame Registry input base stored)
open CodeIntentExecution (Proposal preview closing opening)
open CodeIntentPlan (plan create cancel fill payments)
open CodeIntentCommit (execute proposal)
open CodeIntentHistory (Local)
open EscrowExecution (Call Context Result)
open Escrow (Config State)
open EscrowJournal (record booked leg)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded} {m : Registry} {c : Config n} {ctx : Context n}
  {s : State n} {i : Nat} {op : Call n} {p : Proposal n} {f : Frame n} {out : Result n}

def Typed (c : Config n) (f : Frame n) :=
  f.custody = c.custody ∧ f.fees = c.fees ∧
  ∀ r, f.row = some r → ∃ a q b d, r.terms.kind = .intent a q b d

theorem typed (localBook : Local s) (got : input m c ctx s i op = some f) : Typed c f := by
  cases op <;> simp [input] at got
  all_goals subst f; exact ⟨rfl,rfl,localBook i⟩

theorem correct (frame : Typed c f) (success : plan f = some p) :
    p.ops = booked c p.row.terms p.row.result := by
  obtain ⟨vault,fees,valid⟩ := frame
  cases act : f.method <;> simp only [plan,act] at success
  case create =>
    simp [create] at success
    obtain ⟨h,rfl⟩ := success
    simp [opening,booked,leg,vault,Nat.ne_of_gt h.2.2.1]
  case cancel =>
    simp [cancel,Option.bind_eq_some_iff] at success
    obtain ⟨r,_,h,rfl⟩ := success
    simp [closing,booked,vault,h.2.1]
  case fill =>
    simp [fill,Option.bind_eq_some_iff] at success
    obtain ⟨r,hit,_,rfl⟩ := success
    obtain ⟨a,q,b,d,k⟩ := valid r hit
    simp [payments,closing,booked,stored,k,vault,fees]
  all_goals contradiction

theorem recorded (ok : CodeIntentImage.Checked x) (localBook : Local s)
    (ran : execute x.file m c ctx s i op = some out) :
    ∃ f p, input m c ctx s i op = some f ∧ f.subject = i ∧ preview x.file f = some p ∧
      proposal x.file m c ctx s i op = some p ∧ out.state.book i = some p.row ∧
      p.ops = record c out.state i ∧
      Ledger.run ctx.auth s.ledger p.ops = some out.state.ledger := by
  obtain ⟨_,_,f,p,seen,key,planOK,pre,eff,saved,_⟩ := CodeIntentCommit.applied ran
  have good := correct (typed localBook seen) ((CodeIntentPlan.proposed ok f).symm.trans planOK)
  have update : out.state.book i = some p.row := by
    rw [saved]
    simp [Escrow.write]
  exact ⟨f,p,seen,key,planOK,pre,update,by rw [record,update]; exact good,eff⟩

end SoraSwap.CodeIntentJournal
