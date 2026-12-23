/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochBind

/-!
Match a signed active-book journal operation against the caller and its
asset helper in the same C10 image. The agreement hypotheses specify
which successful path was taken and which storage cells the host serves.
-/
namespace SoraSwap.CodeEpochPrincipal
open CodeEpochMachine (Host)
open CodeEpochOrder (Agrees present amountLog)
open CodeC10Policy (Loaded)
open CodeEpochBlocks (load)
open CodeEpochMove (Answers)
open CodeEpochSigned (Paid Single)
open AuctionPosted (Manager Action State Route)
open Ledger (Op)

variable {n : Nat} {x : Loaded} {c : Manager n} {id : Nat}
  {user : Fin n} {s v finish : State n} {r : Route} {t : AssetIntent.Ticket}
  {left right : List (Op n)} {op : Op n} {auth : Ledger.Admit n}

def Applied (result : Option (List (Op n))) (auth : Ledger.Admit n) (s v : State n) (op : Op n) :=
  result = some [op] ∧ result.bind (Ledger.run auth s.ledger) = some v.ledger

theorem only {result : Option (List (Op n))}
    (selected : result = some [op]) (paid : Ledger.step auth s.ledger op = some v.ledger) :
    Applied result auth s v op := by
  simp [Applied,selected,Ledger.run,paid]

theorem submit (ok : CodeEpochImage.Checked x) {side q limit : Nat}
    (signed : Paid c s v finish t user left op right r id (.submit side q limit))
    (paid : Ledger.step auth s.ledger op = some v.ledger)
    {main move : Host} (readHost : Host)
    (path : Agrees main (CodeEpochSubmit.replies (side == 1) (!s.book.free.isEmpty) true)
      (CodeEpochSubmit.submitted (side == 1) (!s.book.free.isEmpty)))
    (answers : Answers move user c.pool.vault q) :
    r = .submit ∧ left = [] ∧ right = [] ∧
    Applied (CodeEpochBind.execute (load x.file) c user q (.root .submit) main readHost move)
      auth s v op := by
  obtain ⟨route,_,single,_⟩ := signed
  refine ⟨route,single.alone.1,single.alone.2,only ?_ paid⟩
  rw [CodeEpochBind.submit ok _ _ path readHost,CodeEpochMove.checked ok.code answers]
  simp [AuctionSettlement.Projection.leg,single.positive,single.distinct,single.transfer]

theorem cancel (ok : CodeEpochImage.Checked x)
    (signed : Paid c s v finish t user left op right r id .cancel)
    (paid : Ledger.step auth s.ledger op = some v.ledger) :
    r = .cancel ∧ left = [] ∧ right = [] ∧
    ∃ cfg paused o j, c.phase = .active cfg paused ∧ s.book.lookup id = some (o,j) ∧
      o.owner = user ∧ o.slot.status = 1 ∧
      ∀ main readHost move : Host,
        Agrees main (CodeEpochCancel.replies o.slot.bid) (CodeEpochCancel.cancelled o.slot.bid) →
        Agrees readHost present amountLog →
        Answers move c.pool.vault user (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) →
        Applied (CodeEpochBind.execute (load x.file) c user
          (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) (.root .cancel) main readHost move)
          auth s v op := by
  obtain ⟨route,_,_,cfg,paused,o,j,phase,_,lookup,_,_,owner,status,_,_,_,single⟩ := signed
  refine ⟨route,single.alone.1,single.alone.2,cfg,paused,o,j,phase,lookup,owner,status,?_⟩
  intro main readHost move path read answers
  apply only _ paid
  rw [CodeEpochBind.cancel ok _ path read,CodeEpochMove.checked ok.code answers]
  simp [AuctionSettlement.Projection.leg,single.positive,single.distinct,single.transfer]

end SoraSwap.CodeEpochPrincipal
