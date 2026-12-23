/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsLineage
import SoraSwap.OptionsRecorded

/-!
Link the original purchase and the final payment across arbitrary user
calls and oracle events. A third party may settle an expired position.
Its buyer, writer, notional, terms and funded cap remain those at issue.
-/
namespace SoraSwap.OptionsMaturity
open OptionsJourney (Event trace run)
open OptionsStream (Frame)
open OptionsNotices (Applied)
open OptionsRelease (Settlement)
open OptionsLineage (Preserved history)
open OptionsPosted (Manager State Route Feed Current)
open OptionsFinish (Final)
open OptionsExercise.Projection (price)
open OptionsCustody.Projection (Ticket)
open OptionsPurchase.Projection (premium collateral)
open NoticeTrace (consistent)
open SignerTimeline (Population)
open PostedHistory (Policy)
open AssetPermit (Approval)
open MultiSigner (Call)

variable {n m p : Nat} {pop : Population} {sc : Ledger.Asset → Nat} {d : Policy n}
  {s z : Frame n m p} {xs l r : List (Event pop n m p)} {prior : Ledger.State n}
  {s0 u w : State n m p} {k : Fin p} {pos other : Ticket n m} {a : Final m}
  {x : Call n} {approval : Approval n} {route : Route} {actor : Fin n}
  {path : OptionsExercise.Projection.Route} {amount : Nat} {f : Feed n}

theorem current (app : Applied d z.manager z.book x w approval route actor (.exercise k path))
    (seen : z.book.cash.book.positions k = some pos) (feed : z.manager.feed k = some f) :
    Current z.manager (z.book.rounds pos.series) f ∧ z.book.slot ≤ z.manager.now approval.ticket := by
  rcases app with app | app
  all_goals
    obtain ⟨_,selected,_⟩ := app.selected
    cases selected with
    | exercise hit oracle _ agrees _ _ _ _ =>
      cases Option.some.inj (hit.symm.trans seen)
      cases Option.some.inj (oracle.symm.trans feed)
      exact ⟨agrees,app.clock⟩

theorem mature {mgr : Manager n m p} {round : OptionsPosted.Round} {now : Nat}
    (ready : Current mgr round f) (stored : round.result = some a.packet)
    (clock : mgr.opening ≤ now) : round.terms.expiry ≤ now := by
  have result := ready.2.2.2.2.2.trans stored
  have hist := OptionsExercise.evidence f.evidence
  obtain ⟨⟨ctx,mem⟩,_⟩ := hist.final _ result
  obtain ⟨time,_,_,_,_,_,_,info⟩ := hist.all _ _ mem
  change ctx.now ≥ f.terms.expiry ∧ _ at info
  rw [← ready.2.1]
  exact Nat.le_trans info.1 (Nat.le_trans time (Nat.le_trans ready.1 clock))

theorem priced (app : Applied d z.manager z.book x w approval route actor (.exercise k path))
    (release : Settlement sc z.manager z.book w x approval actor k path pos amount)
    (opening : z.manager.opening ≤ z.book.slot)
    (kept : Preserved s z k pos xs) (loc : xs = l ++ .publish a :: r)
    (same : pos.series = a.series) :
    let round := s.book.rounds pos.series
    let full := history s k pos.series xs
    round.terms.expiry ≤ z.manager.now approval.ticket ∧
    (path = .expired ∨ (path = .outperformance ∧ actor = pos.buyer)) ∧
    OptionsExercise.Published round.terms round.previous (z.manager.now approval.ticket) full a.packet ∧
    amount = min (price round.terms pos.notional (OptionsExercise.highest full) a.packet.data) pos.locked := by
  obtain ⟨f,msg,feed,rights,published,paid,_⟩ := release.2.1
  obtain ⟨currentFeed,clock⟩ := current app release.1 feed
  have stored := (kept.once loc same).2.1
  have expired := mature currentFeed stored (Nat.le_trans opening clock)
  have result := currentFeed.2.2.2.2.2.trans stored
  have mode : msg = a.packet ∧ (path = .expired ∨ (path = .outperformance ∧ actor = pos.buyer)) := by
    have lane := rights.2.2
    cases path with
    | shout => exact False.elim (Nat.not_lt_of_ge expired lane.2.2.1)
    | outperformance =>
      exact ⟨Option.some.inj (lane.2.2.2.1.symm.trans result),.inr ⟨rfl,lane.1.symm⟩⟩
    | expired => exact ⟨Option.some.inj (lane.2.1.symm.trans result),.inl rfl⟩
  obtain ⟨rfl,way⟩ := mode
  have entire : f.log = history s k pos.series xs := by
    rw [← kept.entries,OptionsPeak.log,feed]; rfl
  dsimp only
  rw [← kept.terms,← kept.previous,← entire]
  exact ⟨expired,way,published,paid⟩

theorem origin (h : OptionsStream.At sc s s prior) (status : consistent prior (trace xs) = true)
    (ok : run sc d s xs = some z) (seen : s.book.cash.book.positions k = some pos)
    (live : pos.closed = false)
    (release : Settlement sc z.manager z.book w x approval actor k path other amount) :
    other = pos ∧ Preserved s z k pos xs := by
  obtain ⟨_,_,_,rights,_⟩ := release.2.1
  exact OptionsLineage.open_end h status ok seen live release.1 rights.2.1

theorem purchase {buy : Approval n} {method : Route} {mgr : Manager n m p}
    {y : Call n} {j : Fin m} {buyer : Fin n} {kind qty : Nat}
    (app : OptionsPosted.Applied d mgr s0 y u buy method buyer (.buy j kind qty))
    (assigned : mgr.position s0.next = some k)
    (h : OptionsStream.At sc ⟨mgr,u⟩ ⟨mgr,u⟩ prior)
    (status : consistent prior (trace xs) = true) (ok : run sc d ⟨mgr,u⟩ xs = some z)
    (close : Applied d z.manager z.book x w approval route actor (.exercise k path))
    (release : Settlement sc z.manager z.book w x approval actor k path pos amount)
    (loc : xs = l ++ .publish a :: r) (same : j = a.series) :
    let round := s0.rounds j
    let full := (xs.filterMap (OptionsLineage.packet mgr k j)).reverse
    pos.buyer = buyer ∧ pos.series = j ∧ pos.notional = qty ∧
    pos.locked = collateral round.series qty ∧ pos.premium = premium round.series qty ∧
    (z.book.rounds j).terms = round.terms ∧
    (z.book.cash.book.seats j).writer = (u.cash.book.seats j).writer ∧
    (path = .expired ∨ (path = .outperformance ∧ actor = buyer)) ∧
    amount = min (price round.terms qty (OptionsExercise.highest full) a.packet.data) pos.locked ∧
    (if amount = 0 then x.inv.ops = [] ∧ w.ledger = z.book.ledger
     else x.inv.ops = [⟨mgr.config.asset,.transfer mgr.config.factory buyer amount⟩]) := by
  obtain ⟨issued,found,_,blank,_,_,_,_,_,_,created,_⟩ := app.purchased
  cases Option.some.inj (found.symm.trans assigned)
  obtain ⟨eq,kept⟩ := origin h status ok created rfl release
  subst pos
  have after := OptionsJourney.kept h status ok
  obtain ⟨_,way,_,priceEq⟩ := priced close release after.current.product.opening kept loc same
  have original : (u.rounds j).terms = (s0.rounds j).terms := by
    rw [app.result]
    simp only [OptionsPosted.write,OptionsPosted.rounds,OptionsCustody.Projection.put,ite_true]
    rfl
  have historyEq : history (pop := pop) ⟨mgr,u⟩ k j xs =
      (xs.filterMap (OptionsLineage.packet mgr k j)).reverse := by
    simp [history,OptionsPeak.log,blank]
  have term : (z.book.rounds j).terms = (u.rounds j).terms := kept.terms
  refine ⟨rfl,rfl,rfl,rfl,rfl,term.trans original,kept.writer,way,?_,?_⟩
  · rw [← original,← historyEq]; exact priceEq
  · rcases release.2.2.2.2.2.2.2.2 with ⟨zero,no,same⟩ | ⟨gt,paid,_⟩
    · rw [ite_eq_left zero]; exact ⟨no,same⟩
    · rw [ite_eq_right (Nat.ne_of_gt gt),paid,after.config]

/-- A successful expiry or outperformance call must actually have a
    matching publication between issue and settlement. An old feed or
    a publication for another series cannot justify the claim. -/
theorem required (h : OptionsStream.At sc s s prior)
    (status : consistent prior (trace xs) = true) (ok : run sc d s xs = some z)
    (seen : s.book.cash.book.positions k = some pos) (live : pos.closed = false)
    (fresh : s.manager.feed k = none)
    (release : Settlement sc z.manager z.book w x approval actor k path other amount)
    (late : path ≠ .shout) :
    ∃ l a r, xs = l ++ .publish a :: r ∧ pos.series = a.series ∧
      l.filterMap (OptionsLineage.final pos.series) = [] ∧
      r.filterMap (OptionsLineage.final pos.series) = [] ∧
      (s.book.rounds pos.series).result = none ∧
      (z.book.rounds pos.series).result = some a.packet := by
  obtain ⟨rfl,kept⟩ := origin h status ok seen live release
  obtain ⟨f,msg,feed,rights,⟨ctx,mem,_⟩,_,_⟩ := release.2.1
  have final : ∃ value, msg.data = .final value := by
    have way := rights.2.2
    cases path with
    | shout => contradiction
    | expired => exact way.2.2
    | outperformance => exact way.2.2.2.2
  obtain ⟨value,last⟩ := final
  have entries := kept.entries
  simp only [history,OptionsPeak.log,feed,fresh,Option.map_some,Option.map_none,Option.getD_some,
    Option.getD_none,List.append_nil] at entries
  rw [entries,List.mem_reverse] at mem
  obtain ⟨event,hit,extracted⟩ := List.mem_filterMap.mp mem
  cases event with
  | item e =>
    cases e with
    | user => contradiction
    | mark a =>
      simp only [OptionsLineage.packet] at extracted
      split at extracted
      · cases extracted; contradiction
      · contradiction
  | publish a =>
    simp only [OptionsLineage.packet] at extracted
    split at extracted
    · rename_i same
      obtain ⟨l,r,loc⟩ := List.append_of_mem hit
      obtain ⟨empty,done,before,after⟩ := kept.once loc same
      exact ⟨l,a,r,loc,same,before,after,empty,done⟩
    · contradiction

end SoraSwap.OptionsMaturity
