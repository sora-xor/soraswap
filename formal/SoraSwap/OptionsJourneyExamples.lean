/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsJourney
import SoraSwap.OptionsStreamExamples

/-!
Synthetic calls from funding through expiry. Alice buys. A second directory
entry requests settlement for Alice, with AssetOps and no admin authority.
The three-account fixture also uses that account for the oracle boundary.
The tests cover product execution and ledger consistency without signed
transaction captures.
-/
namespace SoraSwap.OptionsJourneyExamples

open OptionsStream (Frame)
open OptionsJourney (Event trace advance run)
open OptionsStreamExamples (sc)
open OptionsPostedExamples (base round opened origin fund deposit unit)
open OptionsPosted (Route State write)
open OptionsNotices (aligned step)
open OptionsCustody.Projection (applyCall)
open AssetPermitExamples (network resolve approve instantiate)
open AssetPermit (Approval matchesRequest)
open PostedExamples (Item selected call allow)
open PostedHistory (Policy lookup lookup_iff batch)
open NoticeTrace (steps notices consistent)
open SignerTimeline (Population)

set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option exponentiation.threshold 512

inductive Product where
  | shout | spread

def purchase : Product → Item
  | .shout => OptionsPostedExamples.buy
  | .spread =>
    ⟨approve "options.factory" "buy_outperformance" Route.buyOutperformance.signature.params
      [("series_id","7"),("notional","4")]
      [.transfer (.fixed 10) .authority (.fixed 1) (.quoted unit)],
     [⟨10,.transfer 0 1 unit⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
     by rw [instantiate] <;> decide +kernel⟩

def users : MultiSigner.Directory := fun i => ⟨if i = 0 then "alice" else "treasury",some⟩
def args : AssetPayload.Fields := [("position_id","1")]
def fields : Submission.Fields
  | "authority" => some "treasury"
  | "contract_address" => some "options.factory"
  | "entrypoint" => some "settle_expired_position"
  | "payload" => AssetPayload.encode args
  | "signature_b64" => some "fixture"
  | _ => none

def request : CanonicalRequest.Request :=
  ⟨network,Submission.post,Submission.callPath,[],BodyCodec.encode fields,2,[111]⟩

def expiry (y : Product) : Approval 3 :=
  ⟨⟨1,request,"options.factory","options.factory","settle_expired_position",Route.expired.signature,args⟩,
    match y with
    | .shout => [.transfer (.fixed 10) (.fixed 1) (.fixed 0) (.quoted (2 * unit))]
    | .spread => []⟩

def settle (y : Product) : MultiSigner.Call 3 :=
  let ops : List (Ledger.Op 3) := match y with
    | .shout => [⟨10,.transfer 1 0 (2 * unit)⟩]
    | .spread => []
  ⟨⟨⟨Route.expired.name,true,.assetOps,.write .transfer⟩,allow,ops⟩,
    some (1,⟨request,rfl,by decide,by simp [request]⟩)⟩

def policy (y : Product) : Policy 3 :=
  ⟨network,users,resolve,[fund.approval,(purchase y).approval,expiry y]⟩

theorem decoded : BodyCodec.decode request.body = fields := by
  apply BodyCodec.round_trip
  intro k value seen
  unfold fields at seen
  split at seen
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,fun _ => AssetPayload.framed seen⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · contradiction

theorem compiled (y : Product) :
    AssetPermit.compile network users AssetSignatures.all resolve (expiry y) = some (settle y).inv.ops := by
  have outer : (expiry y).ticket.fields = fields := decoded
  have valid : (expiry y).ticket.check network users AssetSignatures.all = true := by
    apply AssetIntent.check_iff.mpr
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,by change Route.expired.signature ∈ _; decide +kernel,?_⟩
    all_goals rw [outer]
    · rfl
    · rfl
    · rfl
    · rfl
    change AssetPayload.read Route.expired.signature (fields "payload") = some args
    apply (AssetPayload.read_iff ?_).mpr
    · exact ⟨List.isPerm_iff.mp (by decide +kernel),rfl⟩
    · intro k h
      have keys : (Route.expired.signature.params.map AssetABI.Param.key).all
          (fun k => decide (':' ∉ BodyCodec.quote k)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp keys k h)
  rw [AssetPermit.compile,valid]
  cases y <;> rfl

theorem buyer {y : Product} {i : Item} (key : i.approval.ticket.key = 0)
    (picked : lookup (PostedExamples.policy [fund,purchase y]) (batch (call i)) = some i.approval) :
    lookup (policy y) (batch (call i)) = some i.approval := by
  obtain ⟨k,q,tag,name,issued⟩ := lookup_iff.mp picked
  have same := key.symm.trans issued.record.2.1
  subst k
  have compile := i.compiled
  rw [AssetPermitExamples.singleton] at compile
  have agree := AssetScope.compile (a := i.approval) (users := users) (other := AssetPermitExamples.users)
    (by rw [key]; exact ⟨rfl,rfl⟩) network AssetSignatures.all resolve
  obtain ⟨valid,lines⟩ := AssetPermit.compile_iff.mp (agree.trans compile)
  refine lookup_iff.mpr ⟨0,q,tag,name,?_,valid,lines⟩
  have diff : matchesRequest 0 q (expiry y) = false := decide_eq_false fun h => Nat.one_ne_zero h.1
  change ([fund.approval,(purchase y).approval] ++ [expiry y]).filter (matchesRequest 0 q) = _
  have drop : [expiry y].filter (matchesRequest 0 q) = [] := by simp [diff]
  rw [List.filter_append,drop,List.append_nil]
  exact issued.sole

theorem picked (y : Product) :
    lookup (policy y) (batch deposit) = some fund.approval ∧
    lookup (policy y) (batch (call (purchase y))) = some (purchase y).approval ∧
    lookup (policy y) (batch (settle y)) = some (expiry y) := by
  have distinct : ((PostedExamples.policy [fund,purchase y]).approvals.map PostedExamples.method).Nodup :=
    by cases y <;> decide +kernel
  have key : (purchase y).approval.ticket.key = 0 := by cases y <;> rfl
  obtain ⟨valid,lines⟩ := AssetPermit.compile_iff.mp (compiled y)
  refine ⟨buyer rfl (selected distinct (.head _)),buyer key (selected distinct (.tail _ (.head _))),
    lookup_iff.mpr ⟨1,request,rfl,rfl,?_,valid,lines⟩⟩
  have no : matchesRequest 1 request fund.approval = false := decide_eq_false fun h => Nat.zero_ne_one h.1
  have other : matchesRequest 1 request (purchase y).approval = false :=
    decide_eq_false fun h => Nat.zero_ne_one (key.symm.trans h.1)
  have yes : matchesRequest 1 request (expiry y) = true := decide_eq_true ⟨rfl,rfl⟩
  simp [policy,no,other,yes]

def manager := {base with
  now := fun t => if t.signature.root = Route.expired.name then 11 else 2
  admin := fun _ => false}

def kind : Product → Nat | .shout => 1 | .spread => 2

def opening (y : Product) : Frame 3 1 1 :=
  let w := {round with series := {round.series with kind := kind y}}
  ⟨manager,{opened with rounds := fun _ => w}⟩

def funded (y : Product) := write (opening y).book 2 OptionsPostedExamples.funded.cash (.fund 0 (10 * unit))
def bought (y : Product) :=
  write (funded y) 2 OptionsPostedExamples.bought.cash (.buy 0 (kind y) (4 * unit))

def high : OptionsMark.Mark 1 := ⟨0,15_000,3,1,3⟩
def prior : Product → Frame 3 1 1
  | .shout => ⟨(OptionsMark.update manager (bought .shout) high).get rfl,
      {(bought .shout) with slot := 3}⟩
  | .spread => ⟨manager,bought .spread⟩

def final : Product → OptionsFinish.Final 1
  | .shout => ⟨0,.shout 12_500,10,2,10⟩
  | .spread => ⟨0,.outperformance 1 1 0 2500,10,3,10⟩

def ready (y : Product) := (OptionsFinish.update (prior y) (final y)).get (by cases y <;> rfl)
def amount : Product → Nat | .shout => 2 * unit | .spread => 0
def finish (y : Product) : Frame 3 1 1 :=
  let s := (ready y).book
  let f := applyCall base.config allow s.cash 2 (.close 0 (amount y))
  ⟨(ready y).manager,write s 11 f (.exercise 0 .expired)⟩

theorem actions (y : Product) :
    step sc manager (policy y) (opening y).book (batch deposit) = some (funded y) ∧
    step sc manager (policy y) (funded y) (batch (call (purchase y))) = some (bought y) ∧
    step sc (ready y).manager (policy y) (ready y).book (batch (settle y)) = some (finish y).book ∧
    step sc (finish y).manager (policy y) (finish y).book (batch (settle y)) = none ∧
    step sc (prior y).manager (policy y) (prior y).book (batch (settle y)) = none := by
  simp only [step,aligned,OptionsPosted.step,OptionsEmpty.step,(picked y).1,(picked y).2.1,
    (picked y).2.2,Option.bind_eq_bind,Option.bind_some]
  have label : OptionsPosted.route (batch deposit).name = some .fund := OptionsPosted.named .fund
  have arg : OptionsPosted.read manager (policy y).resolve fund.approval.ticket .fund =
      some (.fund 0 (10 * unit)) := rfl
  have who : (policy y).resolve.account ((policy y).users fund.approval.ticket.key).account = some 0 := rfl
  simp only [label,who,arg,Option.bind_some]
  cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def purchases (p : Population) (y : Product) : List (Event p 3 1 1) :=
  [.item (.user (.invoke deposit true)),.item (.user (.invoke (call (purchase y)) true))]

def marks (p : Population) : Product → List (Event p 3 1 1)
  | .shout => [.item (.mark high)]
  | .spread => []

def issue (p : Population) (y : Product) := purchases p y ++ marks p y
def publish (p : Population) (y : Product) := issue p y ++ [.publish (final y)]
def claim (p : Population) (y : Product) : Event p 3 1 1 := .item (.user (.invoke (settle y) true))
def journey (p : Population) (y : Product) := publish p y ++ [claim p y]

theorem purchased (p : Population) (y : Product) :
    run sc (policy y) (opening y) (purchases p y) = some ⟨manager,bought y⟩ := by
  have first : advance sc (policy y) (opening y) (.item (.user (.invoke deposit true)) : Event p 3 1 1)
      = some ⟨manager,funded y⟩ := by
    change (step sc manager (policy y) (opening y).book (batch deposit)).map _ = _
    rw [(actions y).1]; rfl
  have second : advance sc (policy y) ⟨manager,funded y⟩
      (.item (.user (.invoke (call (purchase y)) true)) : Event p 3 1 1) = some ⟨manager,bought y⟩ := by
    rw [advance,OptionsStream.advance,(actions y).2.1]
    rfl
  simp only [purchases,run,first,second,Option.bind_some]

theorem published (p : Population) (y : Product) :
    run sc (policy y) (opening y) (issue p y) = some (prior y) ∧
    run sc (policy y) (opening y) (publish p y) = some (ready y) := by
  have before : run sc (policy y) (opening y) (issue p y) = some (prior y) := by
    rw [issue,OptionsJourney.append,purchased]
    cases y <;> rfl
  refine ⟨before,?_⟩
  rw [publish,OptionsJourney.append,before,Option.bind_some,run,advance]
  have ok : OptionsFinish.update (prior y) (final y) = some (ready y) := (Option.some_get _).symm
  rw [ok]; rfl

theorem completed (p : Population) (y : Product) :
    run sc (policy y) (opening y) (journey p y) = some (finish y) := by
  rw [journey,OptionsJourney.append,(published p y).2,Option.bind_some,run,claim,advance,
    OptionsStream.advance,(actions y).2.2.1]
  rfl

theorem initial (y : Product) : OptionsStream.At sc (opening y) (opening y) origin := by
  exact OptionsStream.initial OptionsStreamExamples.initial.product.safe (by cases y <;> decide +kernel) rfl rfl

theorem consistent_trace (p : Population) (y : Product) :
    consistent origin (trace (journey p y)) = true ∧
    notices (trace (journey p y)) = [batch deposit,batch (call (purchase y)),batch (settle y)] ∧
    PostedHistory.posted origin (steps (trace (journey p y))) =
      [batch deposit,batch (call (purchase y))] ++
        (match y with | .shout => [batch (settle y)] | .spread => []) := by
  cases y <;> exact ⟨rfl,rfl,rfl⟩

theorem kept (p : Population) (y : Product) :
    OptionsJourney.At sc (opening y) (finish y)
      (MultiSigner.ledger origin (steps (trace (journey p y)))) := by
  exact OptionsJourney.kept (initial y) (consistent_trace p y).1 (completed p y)

theorem caller (p : Population) (y : Product) :
    OptionsNotices.Applied (policy y) (ready y).manager (ready y).book (settle y) (finish y).book
      (expiry y) .expired 2 (.exercise 0 .expired) := by
  have valid : consistent origin (trace (publish p y)) = true := by cases y <;> rfl
  have before := (OptionsJourney.kept (initial y) valid (published p y).2).current
  have move : Ledger.run (settle y).inv.auth
      (MultiSigner.ledger origin (steps (trace (publish p y)))) (settle y).inv.ops =
        some (finish y).book.ledger := by cases y <;> rfl
  obtain ⟨_,_,a,r,actor,i,app,_⟩ := OptionsNotices.advance (x := settle y) before.scale before.product
    move (actions y).2.2.1
  have approval := Option.some.inj ((lookup_iff.mpr app.approved).symm.trans (picked y).2.2)
  subst a
  have name : r.name = Route.expired.name := app.elim (fun h => h.entry.symm) (fun h => h.entry.symm)
  have route : r = .expired := Option.some.inj (by rw [← OptionsPosted.named r,name,OptionsPosted.named])
  subst r
  have who : ((expiry y).ticket.fields "authority").bind resolve.account = some actor :=
    app.elim (fun h => h.authority) (fun h => h.authority)
  obtain ⟨_,_,_,_,issued⟩ := app.approved
  rw [issued.valid.authority] at who
  have actorId : actor = 2 := Option.some.inj who.symm
  subst actor
  have input := app.elim (fun h => h.decoded) (fun h => h.decoded)
  have action : i = .exercise 0 .expired := by cases y <;> exact Option.some.inj input.symm
  subst i
  exact app

def select (y : Product) (actor oracle : Fin 3) (enabled : Bool) := do
  let f ← (ready y).manager.feed 0
  let pos ← (ready y).book.cash.book.positions 0
  OptionsExercise.Projection.select ((ready y).book.rounds pos.series).terms
    ⟨actor,oracle,false,enabled,11,2⟩ f.row pos .expired

theorem rights (y : Product) (actor oracle : Fin 3) :
    select y actor oracle true = some (final y).packet ∧ select y actor oracle false = none := by
  cases y <;> exact ⟨rfl,rfl⟩

theorem balances (y : Product) :
    (finish y).book.next = 2 ∧ (finish y).book.cash.book.reserved = 0 ∧
    (finish y).book.cash.book.free = 11 * unit - amount y ∧
    (finish y).book.cash.book.settled = amount y ∧
    ((finish y).book.cash.book.positions 0).map (·.closed) = some true ∧
    (finish y).book.ledger.balance 10 0 = 13 * unit + amount y ∧
    (finish y).book.ledger.balance 10 1 = 11 * unit - amount y ∧
    (finish y).book.ledger.balance 10 2 = 0 := by
  cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem rejected (p : Population) (y : Product) (tail : List (Event p 3 1 1)) :
    run sc (policy y) (opening y) (issue p y ++ [claim p y]) = none ∧
    run sc (policy y) (opening y) (publish p y ++ [.publish (final y)]) = none ∧
    run sc (policy y) (opening y) (journey p y ++ claim p y :: tail) = none := by
  have yes : OptionsFinish.update (prior y) (final y) = some (ready y) := (Option.some_get _).symm
  have duplicate : OptionsFinish.update (ready y) (final y) = none := OptionsFinish.no_replay yes rfl
  refine ⟨?_,?_,?_⟩
  · rw [OptionsJourney.append,(published p y).1,Option.bind_some,run,claim,advance,OptionsStream.advance,
      (actions y).2.2.2.2]
    rfl
  · rw [OptionsJourney.append,(published p y).2,Option.bind_some,run,advance,duplicate]
    rfl
  · rw [OptionsJourney.append,completed,Option.bind_some,run,claim,advance,OptionsStream.advance,
      (actions y).2.2.2.1]
    rfl

def noMark (p : Population) :=
  purchases p .shout ++ [.publish (final .shout),claim p .shout]

/-- Removing the higher early observation preserves the user trace. The
    final alone would only pay one unit, so the quoted two-unit leg fails. -/
theorem omitted (p : Population) :
    trace (noMark p) = trace (journey p .shout) ∧
    run sc (policy .shout) (opening .shout) (noMark p) = none := by
  let before := (⟨manager,bought .shout⟩ : Frame 3 1 1)
  let after := (OptionsFinish.update before (final .shout)).get rfl
  have done : OptionsFinish.update before (final .shout) = some after := (Option.some_get rfl).symm
  have denied : step sc after.manager (policy .shout) after.book (batch (settle .shout)) = none := by
    simp only [step,aligned,OptionsPosted.step,OptionsEmpty.step,(picked .shout).2.2,
      Option.bind_eq_bind,Option.bind_some]
    apply Option.isNone_iff_eq_none.mp
    dsimp only [after,before]
    decide +kernel
  refine ⟨rfl,?_⟩
  rw [noMark,OptionsJourney.append,purchased,Option.bind_some,run,advance,done,Option.bind_some,run,
    claim,advance,OptionsStream.advance,denied]
  rfl

end SoraSwap.OptionsJourneyExamples
