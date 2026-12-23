/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowPlan

/-!
Only a live permission, matching key, returned proposal and successful
ledger operation can commit the new row. The trigger names its key in
the event. The expected ID is the journal correlation key.
-/
namespace SoraSwap.CodeEscrowCommit
open CodeEscrowDecode (Proposal preview closing)
open CodeEscrowSelect (input Frame base stored)
open CodeEscrowPlan (plan release opening take cancel refund)
open CodePolicy (Loaded)
open Escrow (Config State Row Outcome write)
open EscrowExecution (Context Call Result)
open EscrowExecution.Projection (perform fund finish move accept resolve venue status)
open Ledger (Admit Op)

variable {n : Nat}

def effect (auth : Admit n) (l : Ledger.State n) : Option (Op n) → Option (Ledger.State n)
  | none => some l
  | some o => Ledger.step auth l o

def post (auth : Admit n) (s : State n) (i : Nat) (p : Proposal n) :=
  (effect auth s.ledger p.op).map fun l => Result.mk (write s i p.row l) p.row.result

def proposal (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) := do
  guard ctx.assetOps
  let f ← input c ctx s i op
  let item ← preview file f
  guard (f.subject = i)
  return item

def execute (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) :=
  (proposal file c ctx s i op).bind (post ctx.auth s i)

def commit (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) :=
  ((execute file c ctx s i op).map Result.state).getD s

variable {x : Loaded} {c : Config n} {ctx : Context n} {s : State n} {i : Nat} {op : Call n}

def authorized (c : Config n) (ctx : Context n) (s : State n) (i : Nat) (op : Call n) :=
  (input c ctx s i op).bind fun f => if f.subject = i then plan f else none

theorem proposed (ok : CodeEscrowImage.Checked x) :
    proposal x.file c ctx s i op = if ctx.assetOps then authorized c ctx s i op else none := by
  unfold proposal authorized
  cases ctx.assetOps <;> cases input c ctx s i op <;>
    simp [guard,CodeEscrowPlan.proposed ok]
  rename_i f
  cases plan f <;> split <;> rfl

def finishRow (ctx : Context n) (s : State n) (i : Nat) (r : Row n) (dst : Fin n)
    (m : Outcome) (c : Config n) :=
  (move ctx.auth s.ledger r.terms.asset c.custody dst r.terms.amount).map (finish ctx s i r m)

theorem released (f : Frame n) (r : Row n) (dst : Fin n) (m : Outcome)
    (who : f.caller = ctx.actor) (whenSlot : f.slot = ctx.slot) (vault : f.custody = c.custody) :
    (release f r dst m).bind (post ctx.auth s i) = finishRow ctx s i r dst m c := by
  by_cases zero : r.terms.amount = 0
  · simp [release,post,effect,finishRow,move,zero,closing,finish,who,whenSlot]
  by_cases same : dst = c.custody
  · simp [release,finishRow,move,zero,same,vault,Nat.pos_of_ne_zero zero]
  · simp [release,post,effect,finishRow,move,zero,same,vault,Nat.pos_of_ne_zero zero,
      Ne.symm same,closing,who,whenSlot]
    rfl

theorem created (c : Config n) (ctx : Context n) (s : State n) (i : Nat) (a : Fin n)
    (coin q : Nat) (h d : Int) :
    let call := Call.openEscrow a coin q h d
    (authorized c ctx s i call).bind (post ctx.auth s i) = perform .escrow c ctx s i call := by
  intro call
  simp only [call,authorized,input,base,Option.bind_some,ite_true,plan,opening,
    perform,fund,move]
  repeat' first | rfl | split | contradiction
  all_goals grind

def Local (s : State n) (i : Nat) :=
  ∀ r, s.book i = some r → venue r.terms.kind = .escrow

private theorem active (r : Row n) : status r.result = 1 ↔ r.result.isNone = true := by
  cases h : r.result with
  | none => simp [status]
  | some z => obtain ⟨a,t,j⟩ := z; cases j <;> simp [status]

private theorem takeResult (f : Frame n) (r : Row n) (b : Bool) (code : Int)
    (who : f.caller = ctx.actor) (whenSlot : f.slot = ctx.slot) (vault : f.custody = c.custody)
    (found : f.row = some r) (kind : venue r.terms.kind = .escrow) :
    (take f b code).bind (post ctx.auth s i) =
      if status r.result = 1 then accept c ctx s i r code b else none := by
  simp only [take,found,Option.bind_some,active]
  split
  · rename_i pass
    rw [released f _ _ _ who whenSlot vault,finishRow]
    cases k : r.terms.kind <;> simp [venue,k,accept,stored,who,whenSlot] at kind pass ⊢
    all_goals grind
  · cases k : r.terms.kind <;> simp [venue,k,accept,stored,who,whenSlot] at *
    all_goals grind

theorem exits (localRow : Local s i) (close : EscrowExecution.closing op) :
    (authorized c ctx s i op).bind (post ctx.auth s i) = perform .escrow c ctx s i op := by
  cases op with
  | openEscrow | openIntent => contradiction
  | accept code =>
    simp only [authorized,input,Option.bind_some,plan,perform,resolve]
    cases found : s.book i with
    | none => simp [base,take,found]
    | some r =>
      let f := {base c ctx s i .accept with code}
      have valid := localRow _ found
      simp only [Option.bind_some,valid,true_and]
      simpa only [base,f,ite_true] using takeResult (s := s) (i := i) f r false code rfl rfl rfl found valid
  | trigger =>
    cases event : ctx.eventId with
    | none =>
      cases code : ctx.eventCode <;> cases found : s.book i <;>
        simp [authorized,input,base,plan,perform,resolve,event,code] <;> split <;> rfl
    | some j =>
      by_cases key : j = i
      · subst j
        cases code : ctx.eventCode with
        | none =>
          cases found : s.book i <;> simp [authorized,input,base,plan,perform,resolve,event,code]
        | some value =>
          cases found : s.book i with
          | none => simp [authorized,input,base,plan,perform,resolve,event,code,take,found]
          | some r =>
            have valid := localRow _ found
            simp only [authorized,input,event,Option.getD_some,Option.bind_some,perform,found,
              valid,true_and,resolve,code,ite_true]
            simpa only [base,plan,ite_true,event,code,Option.isSome_some,Option.bind_some] using
              takeResult (s := s) (i := i) (base c ctx s i .trigger) r true value rfl rfl rfl found valid
      · cases code : ctx.eventCode <;> cases found : s.book i <;>
          simp [authorized,input,base,perform,resolve,event,code,key]
  | cancel | refund | fill =>
    cases found : s.book i with
    | none => simp [authorized,input,base,perform,plan,refund,cancel,found]
    | some r =>
      have valid := localRow _ found
      cases k : r.terms.kind <;> simp [venue,k] at valid
      all_goals simp only [authorized,input,Option.bind_some,Option.bind_none,base,perform,found,
        plan,refund,cancel,active,k,venue,resolve,ite_true,true_and]
      all_goals repeat' first | rfl | split | contradiction
      all_goals try rw [released (c := c) _ _ _ _ rfl rfl rfl,finishRow]
      all_goals grind

theorem posted (ok : CodeEscrowImage.Checked x) (localRow : Local s i) :
    execute x.file c ctx s i op = EscrowExecution.Projection.execute .escrow c ctx s i op := by
  rw [execute,proposed ok,EscrowExecution.Projection.execute]
  simp only [true_or,and_true]
  split
  · cases op with
    | openEscrow => exact created _ _ _ _ _ _ _ _ _
    | openIntent => simp [authorized,input,perform]
    | _ => exact exits localRow (by trivial)
  · rfl

theorem rejected (fail : proposal x.file c ctx s i op = none ∨
    ∃ p, proposal x.file c ctx s i op = some p ∧ effect ctx.auth s.ledger p.op = none) :
    execute x.file c ctx s i op = none ∧ commit x.file c ctx s i op = s := by
  rcases fail with fail | ⟨p,h,fail⟩ <;> simp [commit,execute,post, *]

theorem applied {out : Result n} (paid : execute x.file c ctx s i op = some out) :
    ctx.assetOps ∧ ∃ f p, input c ctx s i op = some f ∧ f.subject = i ∧
      preview x.file f = some p ∧ proposal x.file c ctx s i op = some p ∧
      effect ctx.auth s.ledger p.op = some out.state.ledger ∧
      out.state = write s i p.row out.state.ledger ∧ out.receipt = p.row.result := by
  obtain ⟨p,proposed,ran⟩ := Option.bind_eq_some_iff.mp paid
  obtain ⟨l,eff,rfl⟩ := Option.map_eq_some_iff.mp ran
  have read := proposed
  simp [proposal,guard,Option.bind_eq_some_iff] at read
  obtain ⟨yes,f,found,pre,eq⟩ := read
  exact ⟨yes,f,p,found,eq,pre,proposed,eff,rfl,rfl⟩

end SoraSwap.CodeEscrowCommit
