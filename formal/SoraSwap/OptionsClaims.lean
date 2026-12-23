/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsMaturity

/-!
Two independently authorized calls in the same reviewed history. The
signed position ID, the factory's purchase counter and the final series
determine which position is priced, paid and permanently closed.
-/
namespace SoraSwap.OptionsClaims
open OptionsJourney (Event trace run)
open OptionsStream (Frame)
open OptionsNotices (Applied Signed)
open OptionsPrivacy (policy exercise)
open OptionsPosted (Manager State Action Route)
open OptionsRecorded (Result)
open OptionsFinish (Final)
open OptionsPurchase.Projection (premium collateral)
open OptionsExercise.Projection (price)
open SignerTimeline (Population)
open NoticeTrace (notices steps)
open MultiSigner (Call events)
open PostedHistory (batch Policy)
open PrincipalCheckpoint (Checkpoint)
open AssetPermit (Approval)
open RequestSigning.Projection (Network)
open WireList (Capture)

variable {n m p : Nat} {pop : Population} {env : SourceBatch.Inputs n}
  {book : List (Approval n)} {sc : Ledger.Asset → Nat} {d : Policy n}
  {s u z : Frame n m p} {chain : UInt16} {net : Network}
  {ins : PrincipalAudit.Inputs pop} {guard : SettlementPrivacy.Policy}
  {start last : Checkpoint n} {xs l r pre mid post : List (Event pop n m p)} {vs : List Capture}
  {x y : Call n} {a : Approval n} {w : State n m p} {act : Action n m p}
  {route : Route} {actor : Fin n} {final : Final m}

def buy (name : String) := name = Route.buyOutperformance.name ∨ name = Route.buyShout.name

theorem bought (app : Applied d u.manager u.book y w a route actor act)
    (root : buy y.inv.entry.name) :
    ∃ j kind qty, act = .buy j kind qty ∧
      OptionsPosted.Applied d u.manager u.book y w a route actor (.buy j kind qty) ∧
      OptionsPosted.SeriesId u.manager a.ticket j ∧
      a.ticket.args.lookup "notional" = some (AssetNumber.magnitude qty) := by
  have entry : y.inv.entry.name = route.name := app.elim (fun h => h.entry) (fun h => h.entry)
  rw [entry] at root
  have which : route = .buyOutperformance ∨ route = .buyShout := by
    unfold buy at root
    cases route <;> revert root <;> decide +kernel
  have fields : OptionsPosted.Fields u.manager d.resolve a.ticket route act :=
    app.elim (fun h => h.fields) (fun h => h.fields)
  have original : OptionsPosted.Applied d u.manager u.book y w a route actor act := by
    rcases app with positive | empty
    · exact positive
    · rcases empty.actions with ⟨_,_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,_,rfl⟩ <;>
        rcases which with rfl | rfl <;> contradiction
  have decoded := original.decoded
  rcases which with rfl | rfl
  all_goals
    obtain ⟨j,_,tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨qty,_,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨j,_,qty,rfl,original,fields⟩

def Protected (pop : Population) (guard : SettlementPrivacy.Policy)
    (xs r : List (Event pop n m p)) (a : Approval n) : Prop :=
  SharedSafety.Protected (steps (trace xs)) a.ticket.key ∧
  (∀ part, List.IsInfix part a.ticket.request.body → ∀ view, CurlRelease.Reading part view →
    PrincipalPrivacy.Hidden (pop.secret a.ticket.key) view) ∧
  PrincipalPrivacy.Protected guard.toSelection (events (steps (trace xs))) a.ticket.request.body ∧
  ∀ b ∈ notices (trace r), ∀ j q, b.tag = some (j,q) → pop.verification j = pop.verification a.ticket.key →
    q ≠ a.ticket.request ∧ CanonicalRequest.signed (pop.sha j) q ≠
      CanonicalRequest.signed (pop.sha a.ticket.key) a.ticket.request

theorem protectedCall (ok : Result chain net env ins guard start last xs vs sc book s z)
    (loc : xs = l ++ .item (.user (.invoke x true)) :: r)
    {out : Ledger.State n}
    (signed : Signed chain net env ins guard start last (trace xs) (trace l) (trace r) vs x out a) :
    Protected pop guard xs r a := by
  have place : trace xs = trace l ++ .invoke x true :: trace r := by simp [loc,trace]
  obtain ⟨key,hidden,body⟩ := OptionsNotices.hidden place signed
  exact ⟨key,hidden,body,fun _ mem _ _ tag same =>
    OptionsNotices.no_reuse ok.coverage.audit place signed mem tag same⟩

theorem claim (ok : Result chain net env ins guard start last xs vs sc book s z)
    (loc : xs = l ++ .item (.user (.invoke x true)) :: r) (root : exercise x.inv.entry.name) :
    ∃ u w a route actor k path pos amount,
      run sc (policy env book) s l = some u ∧
      Applied (policy env book) u.manager u.book x w a route actor (.exercise k path) ∧
      Signed chain net env ins guard start last (trace xs) (trace l) (trace r) vs x w.ledger a ∧
      Protected pop guard xs r a ∧ OptionsPosted.PositionId u.manager a.ticket k ∧
      OptionsRelease.Settlement sc u.manager u.book w x a actor k path pos amount ∧
      z.book.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} ∧
      (∀ next ticket who mode, OptionsPosted.plan next z.book ticket who (.exercise k mode) = none) := by
  obtain ⟨u,w,a,route,actor,act,first,_,_,app,signed,before,after,_,_,later⟩ := ok.calls _ _ _ loc
  obtain ⟨k,path,rfl,position⟩ := OptionsRelease.action app root
  obtain ⟨pos,amount,details⟩ := OptionsRelease.award app before.current.product before.current.scale
  obtain ⟨_,calls⟩ := later.custody
  have remains := (OptionsCustody.accounting after.product.ready.1 calls).2.2.1 k _ details.2.2.2.2.1 rfl
  exact ⟨u,w,a,route,actor,k,path,pos,amount,first,app,signed,protectedCall ok loc signed,position,
    details,remains,OptionsRelease.spent remains rfl⟩

/-- Recover the segment between a particular purchase and a later call.
    Cuts retain the original capture indices and the actual starting balances. -/
theorem interval {before : Frame n m p}
    (ok : Result chain net env ins guard start last xs vs sc book s z)
    (loc : xs = pre ++ .item (.user (.invoke y true)) :: (mid ++ post))
    (head : run sc (policy env book) s pre = some before)
    (one : OptionsNotices.step sc before.manager (policy env book) before.book (batch y) = some w)
    (next : run sc (policy env book) s (pre ++ .item (.user (.invoke y true)) :: mid) = some u) :
    run sc (policy env book) ⟨before.manager,w⟩ mid = some u ∧
    NoticeTrace.consistent w.ledger (trace mid) = true := by
  have entered : OptionsJourney.advance sc (policy env book) before
      (.item (.user (.invoke y true)) : Event pop n m p) = some ⟨before.manager,w⟩ := by
    rw [OptionsJourney.advance,OptionsStream.advance,one]; rfl
  rw [OptionsJourney.append,head,Option.bind_some,OptionsJourney.run,entered,Option.bind_some] at next
  refine ⟨next,?_⟩
  have place : trace xs = trace pre ++ .invoke y true :: (trace mid ++ trace post) := by
    simp [loc,trace]
  obtain ⟨initial,out,paid,rest⟩ := NoticeTrace.occurrence ok.coverage.audit.status place
  have prior := (OptionsJourney.kept ok.initial initial head).current
  obtain ⟨after,_⟩ := OptionsNotices.advance prior.scale prior.product paid one
  rw [NoticeTrace.append,Bool.and_eq_true] at rest
  rw [after.balances]; exact rest.1

theorem parsed {k : Fin p} {path : OptionsExercise.Projection.Route}
    (app : Applied d u.manager u.book x w a route actor (.exercise k path)) :
    OptionsPosted.key u.manager a.ticket = some k := by
  have decoded : OptionsPosted.read u.manager d.resolve a.ticket route = some (.exercise k path) :=
    app.elim (fun h => h.decoded) (fun h => h.decoded)
  have fields : OptionsPosted.Fields u.manager d.resolve a.ticket route (.exercise k path) :=
    app.elim (fun h => h.fields) (fun h => h.fields)
  cases route <;> cases path <;> try contradiction
  all_goals
    obtain ⟨id,hit,same⟩ := Option.bind_eq_some_iff.mp decoded
    cases same
    exact hit

/-- Matching the decoded signed ID to the purchase counter and taking
    an expiry or outperformance route determines the unique intervening
    publication, including the exact series and time of the final price. -/
theorem paired (ok : Result chain net env ins guard start last xs vs sc book s z)
    (loc : xs = pre ++ .item (.user (.invoke y true)) ::
      (mid ++ .item (.user (.invoke x true)) :: post))
    (purchase : buy y.inv.entry.name) (close : exercise x.inv.entry.name) :
    let left := pre ++ .item (.user (.invoke y true)) :: mid
    let right := mid ++ .item (.user (.invoke x true)) :: post
    ∃ before issued order buyRoute buyer j kind qty u paid receipt method actor k path pos amount,
      run sc (policy env book) s pre = some before ∧
      run sc (policy env book) ⟨before.manager,issued⟩ mid = some u ∧
      OptionsPosted.Applied (policy env book) before.manager before.book y issued order buyRoute
        buyer (.buy j kind qty) ∧
      Signed chain net env ins guard start last (trace xs) (trace pre) (trace right) vs y
        issued.ledger order ∧ Protected pop guard xs right order ∧
      OptionsPosted.SeriesId before.manager order.ticket j ∧
      order.ticket.args.lookup "notional" = some (AssetNumber.magnitude qty) ∧
      Applied (policy env book) u.manager u.book x paid receipt method actor (.exercise k path) ∧
      Signed chain net env ins guard start last (trace xs) (trace left) (trace post) vs x
        paid.ledger receipt ∧ Protected pop guard xs post receipt ∧
      OptionsPosted.PositionId u.manager receipt.ticket k ∧
      OptionsRelease.Settlement sc u.manager u.book paid x receipt actor k path pos amount ∧
      z.book.cash.book.positions k = some {pos with closed := true,paid := amount,locked := 0} ∧
      (OptionsPosted.number receipt.ticket "position_id" = some before.book.next → path ≠ .shout →
        ∃ l final r, mid = l ++ .publish final :: r ∧ j = final.series ∧
        l.filterMap (OptionsLineage.final j) = [] ∧ r.filterMap (OptionsLineage.final j) = [] ∧
        (u.book.rounds j).result = some final.packet ∧
        let series := before.book.rounds j
        let log := (mid.filterMap (OptionsLineage.packet before.manager k j)).reverse
        pos.buyer = buyer ∧ pos.series = j ∧ pos.notional = qty ∧
        pos.locked = collateral series.series qty ∧ pos.premium = premium series.series qty ∧
        (u.book.rounds j).terms = series.terms ∧
        (u.book.cash.book.seats j).writer = (issued.cash.book.seats j).writer ∧
        (path = .expired ∨ (path = .outperformance ∧ actor = buyer)) ∧
        amount = min (price series.terms qty (OptionsExercise.highest log) final.packet.data) pos.locked ∧
        (if amount = 0 then x.inv.ops = [] ∧ paid.ledger = u.book.ledger
         else x.inv.ops = [⟨before.manager.config.asset,
            .transfer before.manager.config.factory buyer amount⟩])) := by
  let left := pre ++ .item (.user (.invoke y true)) :: mid
  have endLoc : xs = left ++ .item (.user (.invoke x true)) :: post := by
    simp [left,loc]
  obtain ⟨before,issued,order,buyRoute,buyer,act,head,one,_,app,first,_,opening,_⟩ := ok.calls _ _ _ loc
  obtain ⟨j,kind,qty,rfl,positive,series,quantity⟩ := bought app purchase
  obtain ⟨u,paid,receipt,method,actor,k,path,pos,amount,next,applied,lastSig,guarded,id,release,done,_⟩ :=
    claim ok endLoc close
  obtain ⟨segment,status⟩ := interval ok loc head one next
  refine ⟨before,issued,order,buyRoute,buyer,j,kind,qty,u,paid,receipt,method,actor,k,path,pos,amount,
    head,segment,positive,first,protectedCall ok loc first,series,quantity,applied,lastSig,guarded,id,
    release,done,?_⟩
  intro index late
  have later := OptionsJourney.kept opening status segment
  have assigned : before.manager.position before.book.next = some k := by
    have mapping : u.manager.position = before.manager.position := by
      have eq := congrArg Manager.position later.fixed
      exact eq
    have read := parsed applied
    rw [OptionsPosted.key,index,Option.bind_some,mapping] at read
    exact read
  obtain ⟨_,found,_,fresh,_,_,_,_,_,_,created,_⟩ := positive.purchased
  cases Option.some.inj (found.symm.trans assigned)
  obtain ⟨l,final,r,whereFinal,same,front,back,_,stored⟩ :=
    OptionsMaturity.required opening status segment created rfl fresh release late
  refine ⟨l,final,r,whereFinal,same,front,back,stored,?_⟩
  exact OptionsMaturity.purchase positive assigned opening status segment applied release whereFinal same

end SoraSwap.OptionsClaims
