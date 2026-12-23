/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsNotices

/-!
The position ID in the protected request identifies the collateral that
is released. A zero award leaves the ledger unchanged and still consumes
the position, the transaction stamp and the signing principal's request.
-/
namespace SoraSwap.OptionsRelease
open OptionsNotices (Applied Signed At Result)
open OptionsPrivacy (exercise policy)
open OptionsPosted (Manager State Route Action plan context)
open OptionsExercise.Projection (price select)
open OptionsCustody.Projection (Ticket)
open NoticeTrace (Entry notices steps)
open MultiSigner (Call events)
open SignerTimeline (Population)
open PostedHistory (Policy)
open AssetPermit (Approval)
open PrincipalCheckpoint (Checkpoint)
open RequestSigning.Projection (Network)
open WireList (Capture)
open LedgerScale (AtScale)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {mgr : Manager n m p} {sc : Ledger.Asset → Nat}
  {s u w z : State n m p} {chain : UInt16} {net : Network} {d : Policy n}
  {inputs : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r : List (Entry pop n)} {vs : List Capture}
  {x : Call n} {prior : Ledger.State n} {a : Approval n} {k : Fin p}
  {route : Route} {actor : Fin n} {act : Action n m p} {path : OptionsExercise.Projection.Route}

theorem action (app : Applied d mgr u x w a route actor act)
    (root : exercise x.inv.entry.name) :
    ∃ k path, act = .exercise k path ∧ OptionsPosted.PositionId mgr a.ticket k := by
  have fields : OptionsPosted.Fields mgr d.resolve a.ticket route act :=
    app.elim (fun h => h.fields) (fun h => h.fields)
  have entry : x.inv.entry.name = route.name := app.elim (fun h => h.entry) (fun h => h.entry)
  rw [entry] at root
  have which : route = .shout ∨ route = .outperformance ∨ route = .expired := by
    unfold exercise at root
    cases route <;> revert root <;> decide +kernel
  rcases which with rfl | rfl | rfl <;> cases act <;> try contradiction
  all_goals
    rename_i k path
    cases path <;> try contradiction
    exact ⟨_,_,rfl,fields⟩

def Settlement (sc : Ledger.Asset → Nat) (mgr : Manager n m p) (u w : State n m p)
    (x : Call n) (a : Approval n) (actor : Fin n) (k : Fin p)
    (path : OptionsExercise.Projection.Route) (pos : Ticket n m) (amount : Nat) :=
  u.cash.book.positions k = some pos ∧
  (∃ f msg, mgr.feed k = some f ∧
    let round := u.rounds pos.series
    let ctx := context mgr a.ticket actor
    OptionsExercise.Rights round.terms ctx f.row pos path msg ∧
    OptionsExercise.Published round.terms round.previous ctx.now f.log msg ∧
    amount = min (price round.terms pos.notional (OptionsExercise.highest f.log) msg.data) pos.locked ∧
    OptionsSettlement.Projection.settle mgr.config x.inv.auth u.cash k round.terms ctx f.row path =
      some w.cash) ∧
  AtScale (sc mgr.config.asset) amount ∧ AtScale (sc mgr.config.asset) (pos.locked - amount) ∧
  w.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} ∧
  (w.cash.book.seats pos.series).free + amount = (u.cash.book.seats pos.series).free + pos.locked ∧
  w.cash.book.reserved + pos.locked = u.cash.book.reserved ∧
  w.cash.book.settled = u.cash.book.settled + amount ∧
  ((amount = 0 ∧ x.inv.ops = [] ∧ w.ledger = u.ledger) ∨
   (0 < amount ∧ x.inv.ops = [⟨mgr.config.asset,.transfer mgr.config.factory pos.buyer amount⟩] ∧
    Ledger.step x.inv.auth u.ledger ⟨mgr.config.asset,.transfer mgr.config.factory pos.buyer amount⟩ =
      some w.ledger))

theorem award (app : Applied d mgr u x w a route actor (.exercise k path))
    (h : At sc mgr s u prior) (scale : sc mgr.config.asset = mgr.scale.val) :
    ∃ pos amount, Settlement sc mgr u w x a actor k path pos amount := by
  rcases app with positive | empty
  · obtain ⟨pos,f,msg,seen,feed,_,_,_,_,rights,published,paid,gt,ops,closed,free,locked,total,move⟩ :=
      positive.settlement h.ready
    obtain ⟨_,other,amount,found,exactAmount,remainder,transfer,_⟩ :=
      OptionsScale.posted positive h.safe.scale scale
    cases Option.some.inj (found.symm.trans seen)
    have eq := transfer.symm.trans ops
    simp only [List.cons.injEq,Ledger.Op.mk.injEq,Ledger.Action.transfer.injEq] at eq
    obtain ⟨⟨_,_,_,rfl⟩,_⟩ := eq
    exact ⟨_,_,seen,⟨f,msg,feed,rights,published,rfl,paid⟩,exactAmount,remainder,
      closed,free,locked,total,.inr ⟨gt,ops,move⟩⟩
  · obtain ⟨pos,f,msg,seen,feed,_,_,_,_,rights,published,paid,zero,ops,closed,free,locked,total,same⟩ :=
      empty.settlement h.ready
    have digits := OptionsScale.remainder (desired := 0) h.safe.scale seen (Nat.dvd_zero _)
    simp only [Nat.zero_min,Nat.sub_zero] at digits
    exact ⟨pos,0,seen,⟨f,msg,feed,rights,published,zero.symm,paid⟩,digits.1,digits.2,
      closed,free,locked,total,.inl ⟨rfl,ops,same⟩⟩

/-- Changing the manager's feed, role or clock cannot reopen a position. -/
theorem spent {pos : Ticket n m} (found : z.cash.book.positions k = some pos)
    (done : pos.closed = true) (next : Manager n m p) (ticket : AssetIntent.Ticket)
    (who : Fin n) (mode : OptionsExercise.Projection.Route) :
    plan next z ticket who (.exercise k mode) = none := by
  cases plan next z ticket who (.exercise k mode) with
  | none => rfl
  | some result =>
    obtain ⟨_,proof⟩ := result
    cases proof with
    | exercise seen _ _ _ _ pick _ _ =>
      cases Option.some.inj (found.symm.trans seen)
      simp [select,done] at pick

theorem settlement (ok : Result chain net env inputs guard start last xs vs sc mgr book s z)
    (loc : xs = l ++ .invoke x true :: r) (root : exercise x.inv.entry.name) :
    ∃ u w a route actor k path pos amount,
      Applied (policy env book) mgr u x w a route actor (.exercise k path) ∧
      Signed chain net env inputs guard start last xs l r vs x w.ledger a ∧
      OptionsPosted.PositionId mgr a.ticket k ∧ Settlement sc mgr u w x a actor k path pos amount ∧
      z.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} ∧
      SharedSafety.Protected (steps xs) a.ticket.key ∧
      PrincipalPrivacy.Protected guard.toSelection (events (steps xs)) a.ticket.request.body ∧
      (∀ b ∈ notices r, ∀ j q, b.tag = some (j,q) → pop.verification j = pop.verification a.ticket.key →
        q ≠ a.ticket.request ∧ CanonicalRequest.signed (pop.sha j) q ≠
          CanonicalRequest.signed (pop.sha a.ticket.key) a.ticket.request) ∧
      (∀ next ticket who mode, plan next z ticket who (.exercise k mode) = none) := by
  obtain ⟨u,w,a,route,actor,act,_,_,app,proof,before,after,_,_,later⟩ := ok.calls _ _ _ loc
  obtain ⟨k,path,rfl,position⟩ := action app root
  obtain ⟨pos,amount,details⟩ := award app before ok.scale
  have closed := details.2.2.2.2.1
  have remains := (later.accounting after.ready).2.2.1 k _ closed rfl
  obtain ⟨key,_,body⟩ := OptionsNotices.hidden loc proof
  exact ⟨u,w,a,route,actor,k,path,pos,amount,app,proof,position,details,remains,key,body,
    fun _ mem _ _ tag same => OptionsNotices.no_reuse ok.audit loc proof mem tag same,spent remains rfl⟩

end SoraSwap.OptionsRelease
