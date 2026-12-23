/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPrincipal

/-! Compose the caller proof with the signer, observer and scanned-output
guarantees of the same journal row. Settlement rows retain their exact
position in the batch and the verified helper on the selected inputs. -/
namespace SoraSwap.CodeEpochReceipt
open AuctionPosted (Action Route State Manager Ready)
open CodeC10Policy (Loaded)
open CodeEpochMachine (Host)
open CodeEpochOrder (Agrees amountLog present)
open CodeEpochPrincipal (Applied)
open CodeEpochBlocks (load)
open CodeEpochMove (Answers)
open MultiSigner (Row Step events journal)
open CodeEpochSigned (Paid)
open Ledger (Op)

variable {n : Nat} {p : SignerTimeline.Population} {d : PostedHistory.Policy n}
  {x : Loaded} {auth : Ledger.Admit n} {s v start finish : State n} {c : Manager n}
  {user : Fin n} {id : Nat} {t : AssetIntent.Ticket} {left right : List (Op n)}
  {op : Op n} {r : Route} {i : Action} {a b : Ledger.State n}
  {xs : List (Step p n)} {before after : List (Row n)} {row : Row n}

def Called (x : Loaded) (auth : Ledger.Admit n) (s v : State n) (c : Manager n)
    (user : Fin n) (id : Nat) (op : Op n) (r : Route) : Action → Prop
  | .submit side q _ =>
    r = .submit ∧ ∀ main readHost move : Host,
      Agrees main (CodeEpochSubmit.replies (side == 1) (!s.book.free.isEmpty) true)
        (CodeEpochSubmit.submitted (side == 1) (!s.book.free.isEmpty)) →
      Answers move user c.pool.vault q →
      Applied (CodeEpochBind.execute (load x.file) c user q (.root .submit) main readHost move)
        auth s v op
  | .cancel =>
    r = .cancel ∧ ∃ cfg paused o j, c.phase = .active cfg paused ∧ s.book.lookup id = some (o,j) ∧
      o.owner = user ∧ o.slot.status = 1 ∧
      ∀ main readHost move : Host,
        Agrees main (CodeEpochCancel.replies o.slot.bid) (CodeEpochCancel.cancelled o.slot.bid) →
        Agrees readHost present amountLog →
        Answers move c.pool.vault user (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) →
        Applied (CodeEpochBind.execute (load x.file) c user
          (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) (.root .cancel) main readHost move)
          auth s v op
  | .settle =>
    r = .settle ∧ ∃ first last, CodeEpochPosting.Matched x.file auth first last c user .settle op

theorem singleStep (alone : left = [] ∧ right = [])
    (first : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b)
    (last : Ledger.run auth b right = some v.ledger) :
    Ledger.step auth s.ledger op = some v.ledger := by
  simp only [alone.1,alone.2,Ledger.run,Option.some.injEq] at first last
  rwa [first,← last]

theorem called (ok : CodeEpochImage.Checked x)
    (signed : Paid c s v finish t user left op right r id i)
    (first : Ledger.run auth s.ledger left = some a)
    (step : Ledger.step auth a op = some b)
    (last : Ledger.run auth b right = some v.ledger) :
    Called x auth s v c user id op r i := by
  cases i with
  | submit side q limit =>
    have paid := singleStep signed.2.2.1.alone first step last
    exact ⟨signed.1,fun _ read _ path answers =>
      (CodeEpochPrincipal.submit ok signed paid read path answers).2.2.2⟩
  | cancel =>
    have alone : left = [] ∧ right = [] := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,single⟩ := signed
      exact single.alone
    have yes := CodeEpochPrincipal.cancel ok signed (singleStep alone first step last)
    exact ⟨yes.1,yes.2.2.2⟩
  | settle =>
    have matched := CodeEpochPosting.matched ok (CodeEpochPosting.selected signed) step
    rw [signed.1] at matched
    exact ⟨signed.1,_,_,matched⟩

theorem atRow (ok : CodeEpochImage.Checked x)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c start)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ l call tail left right u w time approval req s v user id r i j delivery,
      WriterReceipt.Receipt d start.ledger xs before row after l call tail left right u w time approval req ∧
      SharedSafety.Protected xs approval.ticket.key ∧
      SharedSafety.Earliest l approval.ticket.key req j delivery ∧
      CodeEpochOrigins.Source (p := p) d c approval req user r id i j delivery ∧
      Paid c s v finish approval.ticket user left row.op right r id i ∧
      Called x call.inv.auth s v c user id row.op r i ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        CodeEpochOrigins.Protected xs approval.ticket.key j delivery codecs creds texts idle files := by
  obtain ⟨l,call,tail,prefixOps,suffixOps,u,w,time,approval,req,s,v,r,user,id,i,j,delivery,
    receipt,secure,_,paid,early,source,pos,_,_,_,protectedFiles⟩ :=
    CodeEpochPosting.atRow ok directory accepted codec initial scanned split
  exact ⟨l,call,tail,prefixOps,suffixOps,u,w,time,approval,req,s,v,user,id,r,i,j,delivery,
    receipt,secure.privateKey,early,source,paid,called ok paid pos.first pos.step pos.last,protectedFiles⟩

end SoraSwap.CodeEpochReceipt
