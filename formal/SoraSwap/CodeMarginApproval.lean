/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginSigned
import SoraSwap.CodeMarginCommit

/-! Reproduce each posted collateral payment using the signed account
key, caller, call arguments and ledger policy. Positive paid movements
prove that the underlying asset exists. Optional storage flags select
the concrete trace without changing the returned amount or writes. -/
namespace SoraSwap.CodeMarginApproval
open MarginPosted (Manager State Route Applied Ready At Segment)
open MarginExecution (Call Update)
open CodeMarginHistory (Attempt role permitted)
open CodeMarginCommit (Presence proposal execute)
open CodeMarginSelect (input)
open CodeMarginSigned (signed prepare decode Exact Origins Paid)
open MultiSigner (Step Row ledger journal events)
open SignerTimeline (Population)
open CodePolicy (Loaded)

variable {n m : Nat}

def attempt (c : Manager n m) (a : AssetPermit.Approval n) (x : MultiSigner.Call n)
    (actor : Fin n) (id : Fin m) (i : Call) : Attempt n m :=
  ⟨actor,id,.account i,fun r => r == .assetOps && c.assetOps a.ticket,
    decide (a.ticket.args.lookup "market_id" = some c.market),true,x.inv.auth⟩

def Reproduced (file : CodeImage.File) (flags : Presence) (c : Manager n m)
    (s : State n m) (x : MultiSigner.Call n) (v : State n m) (a : AssetPermit.Approval n)
    (actor : Fin n) (id : Fin m) (i : Call) (out : Update n) :=
  let b := attempt c a x actor id i
  execute file flags c.config s b = some v ∧
    (role b.method = .assetOps ∧ b.granted .assetOps = true ∧ s.ledger.policy c.config.asset ≠ .absent) ∧
    ∃ q, CodeMarginRuntime.preview file
        (input c.config s b flags.configured flags.stored flags.explicit) = some q ∧
      proposal file flags c.config s b = some q ∧ q.ops = x.inv.ops ∧
      CodeMarginPosting.post s b q = some v ∧ Ledger.run x.inv.auth s.ledger q.ops = some v.ledger ∧
      q = CodeMarginPlan.effect c.config i out

variable {g : Loaded} {flags : Presence} {c : Manager n m} {actor : Fin n} {r : Route}
  {i : Call} {id : Fin m} {d : PostedHistory.Policy n} {a : AssetPermit.Approval n}
  {s v start finish : State n m} {x : MultiSigner.Call n} {out : Update n}

theorem permission (app : Applied d c s x v a r actor id i out) :
    let b := attempt c a x actor id i
    role b.method = .assetOps ∧ b.granted .assetOps = true ∧ permitted s b = true := by
  have fields := app.fields
  cases r <;> cases i <;> try contradiction
  · simp [attempt,role,permitted,fields.1,app.granted]
  · simp [attempt,role,permitted,app.granted]
  · simp [attempt,role,permitted,app.granted]

theorem definition (app : Applied d c s x v a r actor id i out) :
    s.ledger.policy c.config.asset ≠ .absent := by
  obtain ⟨u,prep,moved,_⟩ := MarginExecution.unpack app.executed
  cases Option.some.inj (prep.symm.trans app.prepared)
  rw [MarginExecution.Projection.move,ite_eq_left app.positive,Ledger.step] at moved
  split at moved
  · rename_i allow
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp allow).2).1
  · contradiction

theorem projected (app : Applied d c s x v a r actor id i out) :
    CodeMarginHistory.execute c.config s (attempt c a x actor id i) = some v ∧
    CodeMarginHistory.packet c.config s (attempt c a x actor id i) = x.inv.ops := by
  refine ⟨?_,?_⟩
  · rw [CodeMarginHistory.execute,ite_eq_left (permission app).2.2]
    exact app.executed
  · simp only [CodeMarginHistory.packet,attempt,app.prepared,Option.map_some,Option.getD_some,
      CodeMarginHistory.payment,ite_eq_left app.positive]
    exact app.payments.symm

theorem reproduced (ok : CodeMarginImage.Checked g) (app : Applied d c s x v a r actor id i out) :
    Reproduced g.file flags c s x v a actor id i out := by
  let b := attempt c a x actor id i
  have hit : execute g.file flags c.config s b = some v :=
    (CodeMarginCommit.applied ok).trans (projected app).1
  obtain ⟨mask,grant,allowed⟩ := permission app
  obtain ⟨_,q,seen,packet,ran,saved⟩ := CodeMarginCommit.effects ok hit
  refine ⟨hit,⟨mask,grant,definition app⟩,q,?_,seen,packet.trans (projected app).2,saved,ran,?_⟩
  · unfold b at seen
    rw [proposal,mask,ite_eq_left grant] at seen
    exact seen
  · rw [CodeMarginCommit.proposed ok,CodeMarginPosting.planned] at seen
    unfold b at seen
    rw [ite_eq_left allowed] at seen
    simp only [attempt,app.prepared,Option.map_some,Option.some.injEq] at seen
    exact seen.symm

variable {p : Population} {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

theorem atRow (ok : CodeMarginImage.Checked g) (flags : Presence)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (MarginPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l x tail u w t a req s v r actor id i out,
      WriterReceipt.Receipt d start.ledger xs before row after l x tail [] [] u w t a req ∧
      SharedSafety.Secure xs l tail t a.ticket.key req ∧
      (∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
        WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
        prepare d.users c d.resolve a.ticket.key delivery.prep = some (actor,r,signed id i)) ∧
      Applied d c s x v a r actor id i out ∧
      At c start s (ledger start.ledger l) ∧ At c start v t ∧
      Segment v finish ∧
      Exact c a.ticket id r i ∧
      decode d.users c d.resolve a.ticket.key req.val.body = some (actor,r,signed id i) ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      Origins d.users c d.resolve xs a.ticket.key req actor r (signed id i) ∧
      MarginPosted.read c a.ticket r = some (id,i) ∧
      Paid c s v actor id [row.op] r i ∧
      Reproduced g.file flags c s x v a actor id i out ∧ x.inv.ops = [row.op] := by
  obtain ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,result,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid⟩ :=
    CodeMarginSigned.atRow directory accepted codec initial scanned split
  exact ⟨l,call,tail,u,w,t,approval,req,pre,post,route,who,j,op,result,receipt,secure,issued,app,
    entry,exit,later,payload,read,authority,origins,parsed,paid,
    reproduced ok app,by simpa using receipt.inside⟩

end SoraSwap.CodeMarginApproval
