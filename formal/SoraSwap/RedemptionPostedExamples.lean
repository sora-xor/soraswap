/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RedemptionPosted
import SoraSwap.PostedExamples

/-! Different signer indices request and settle. A denied second leg rolls
    back the NAV payment. The grant for a second complete payment succeeds
    on the remaining balances, but the closing status prevents it. -/
namespace SoraSwap.RedemptionPostedExamples
open AssetPermitExamples (network resolve approve)
open AssetPermit (Approval matchesRequest)
open PostedExamples (allow)
open RedemptionPosted (Manager State Route Ready step)
open Redemption.Projection (initial execute)
open PostedHistory (Policy batch scan posted lookup)
open MultiSigner (Step Call)
open SignerTimeline (Population)

set_option exponentiation.threshold 512
set_option maxHeartbeats 1200000

def unit := 10 ^ 28
def cfg : Redemption.Config 3 := ⟨2,1,10,20,unit⟩
def manager : Manager 3 1 :=
  ⟨"rwa.market","lot",cfg,fun _ => "claim",fun i j _ => Subsingleton.elim i j,
    fun _ => false,fun t => if t.key = 0 then 3 else 7203,fun _ => true⟩

def opening : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 6 * unit else if a = 20 then 8 * unit else 0,
   fun a i => if a = 10 ∧ i ≠ 2 then 3 * unit else if a = 20 ∧ i = 2 then 8 * unit else 0⟩

def start : State 3 1 := ⟨initial opening (unit * 3 / 2) (6 * unit),2⟩
def funded : State 3 1 :=
  ⟨(execute cfg allow start.book 0 3 (.request 0 (3 * unit) (4 * unit))).getD start.book,3⟩
def paid : State 3 1 :=
  ⟨(execute cfg allow funded.book 2 7203 (.settle 0)).getD funded.book,7203⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro a
    by_cases h : a = 10
    · subst a; decide +kernel
    by_cases g : a = 20
    · subst a; decide +kernel
    · simp [opening,h,g]; rfl
  exact ⟨by decide,Redemption.initial_covered cfg _ _ _ backed,by intro i h; contradiction⟩

def users : MultiSigner.Directory :=
  fun j => ⟨if j = 0 then "alice" else "treasury",some⟩

def escrow := approve "rwa.market" "request_redemption" Route.request.signature.params
  [("market_id","lot"),("redemption_id","claim"),("shares","3"),("min_payout","4")]
  [.transfer (.fixed 10) .authority (.fixed 1) (.param "shares")]

def args : AssetPayload.Fields := [("redemption_id","claim")]

def fields : Submission.Fields
  | "authority" => some "treasury"
  | "contract_address" => some "rwa.market"
  | "entrypoint" => some "settle_redemption"
  | "payload" => AssetPayload.encode args
  | "signature_b64" => some "fixture"
  | _ => none

def request : CanonicalRequest.Request :=
  ⟨network,Submission.post,Submission.callPath,[],BodyCodec.encode fields,2,[111]⟩

def settle : Approval 3 :=
  ⟨⟨1,request,"rwa.market","rwa.market","settle_redemption",Route.settle.signature,args⟩,
    [.transfer (.fixed 20) .authority (.fixed 0) (.quoted (4 * unit)),
     .transfer (.fixed 10) (.fixed 1) .authority (.quoted (3 * unit))]⟩

def policy : Policy 3 := ⟨network,users,resolve,[escrow,settle]⟩

def fund : Call 3 :=
  ⟨⟨⟨Route.request.name,true,.assetOps,.write .transfer⟩,allow,[⟨10,.transfer 0 1 (3 * unit)⟩]⟩,
    some (0,⟨escrow.ticket.request,rfl,by decide,by simp [escrow,approve,AssetPermitExamples.request]⟩)⟩

def pay : Call 3 :=
  ⟨⟨⟨Route.settle.name,true,.assetOps,.both (.write .transfer) (.write .transfer)⟩,allow,
    [⟨20,.transfer 2 0 (4 * unit)⟩,⟨10,.transfer 1 2 (3 * unit)⟩]⟩,
    some (1,⟨request,rfl,by decide,by simp [request]⟩)⟩

theorem inputs :
    BodyCodec.decode request.body = fields := by
  apply BodyCodec.round_trip
  intro key s seen
  unfold fields at seen
  split at seen
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,fun _ => AssetPayload.framed seen⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · contradiction

theorem compiled :
    AssetPermit.compile network users AssetSignatures.all resolve escrow = some fund.inv.ops ∧
    AssetPermit.compile network users AssetSignatures.all resolve settle = some pay.inv.ops := by
  constructor
  · have h : AssetPermitExamples.run escrow = some fund.inv.ops := by
      unfold escrow
      rw [AssetPermitExamples.instantiate] <;> decide +kernel
    rw [AssetPermitExamples.singleton] at h
    exact (AssetScope.compile (a := escrow) (users := users) (other := AssetPermitExamples.users)
      ⟨rfl,rfl⟩ network AssetSignatures.all resolve).trans h
  · have outer : settle.ticket.fields = fields := inputs
    have valid : settle.ticket.check network users AssetSignatures.all = true := by
      apply AssetIntent.check_iff.mpr
      refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,by decide +kernel,?_⟩
      all_goals rw [outer]
      · rfl
      · rfl
      · rfl
      · rfl
      apply (AssetPayload.read_iff ?_).mpr
      · exact ⟨List.isPerm_iff.mp (by decide +kernel),rfl⟩
      · intro k h
        have keys : (settle.ticket.signature.params.map AssetABI.Param.key).all
            (fun k => decide (':' ∉ BodyCodec.quote k)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp keys k h)
    rw [AssetPermit.compile,valid]
    rfl

theorem picked :
    lookup policy (batch fund) = some escrow ∧ lookup policy (batch pay) = some settle := by
  obtain ⟨v,w⟩ := AssetPermit.compile_iff.mp compiled.1
  obtain ⟨u,t⟩ := AssetPermit.compile_iff.mp compiled.2
  have one : matchesRequest 0 escrow.ticket.request escrow = true := decide_eq_true ⟨rfl,rfl⟩
  have two : matchesRequest 1 request settle = true := decide_eq_true ⟨rfl,rfl⟩
  have diff : matchesRequest 0 escrow.ticket.request settle = false :=
    decide_eq_false fun h => Nat.one_ne_zero h.1
  have other : matchesRequest 1 request escrow = false :=
    decide_eq_false fun h => Nat.zero_ne_one h.1
  refine ⟨PostedHistory.lookup_iff.mpr ⟨0,escrow.ticket.request,rfl,rfl,?_,v,w⟩,
    PostedHistory.lookup_iff.mpr ⟨1,request,rfl,rfl,?_,u,t⟩⟩ <;>
    simp only [policy,List.filter_cons,one,two,diff,other,List.filter_nil,
      Bool.false_eq_true,ite_true,ite_false]

theorem moves :
    step policy manager start (batch fund) = some funded ∧
    step policy manager funded (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with now := fun _ => 7204} funded (batch pay) = none ∧
    step policy {manager with assetOps := fun _ => false} funded (batch pay) = none ∧
    step policy {manager with other := fun _ => true} start (batch fund) = none := by
  have value : RedemptionPosted.read manager escrow.ticket .request =
      some (.request 0 (3 * unit) (4 * unit)) := rfl
  have route : RedemptionPosted.route (batch fund).name = some .request := rfl
  simp only [step,picked.1,picked.2,route,value,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def denied : Call 3 := {pay with inv := {pay.inv with auth := fun _ o => decide (o.asset ≠ 10)}}
def history (p : Population) : List (Step p 3) := [.invoke fund,.invoke denied,.invoke pay]

theorem rollback :
    (∃ u, Ledger.run denied.inv.auth funded.ledger (pay.inv.ops.take 1) = some u ∧
      Ledger.run denied.inv.auth u (pay.inv.ops.drop 1) = none) ∧
    Ledger.commit denied.inv.auth funded.ledger denied.inv.ops = funded.ledger := ⟨⟨_,rfl,rfl⟩,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  have list : posted start.ledger (history p) = [batch fund,batch pay] := rfl
  refine ⟨?_,rfl⟩
  simp only [list,scan,moves.1,moves.2.1,Option.bind_some]

theorem checked (p : Population) :
    RedemptionPosted.Checked policy manager start (history p) paid :=
  RedemptionPosted.verified ready (replay p).1

theorem balances :
    funded.book.reserved = 3 * unit ∧ funded.ledger.balance 10 1 = 6 * unit ∧
    paid.book.total = 3 * unit ∧ paid.book.reserved = 0 ∧
    paid.ledger.balance 10 2 = 3 * unit ∧ paid.ledger.balance 10 1 = 3 * unit ∧
    paid.ledger.balance 20 0 = 4 * unit ∧ paid.ledger.balance 20 2 = 4 * unit ∧
    (paid.book.ticket 0).map Redemption.Ticket.status = some 2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted start.ledger (history p ++ [.invoke pay])) = none := by
  have list : posted start.ledger (history p ++ [.invoke pay]) =
      [batch fund,batch pay,batch pay] := rfl
  refine ⟨rfl,?_⟩
  simp only [list,scan,moves.1,moves.2.1,moves.2.2.1,Option.bind_some,Option.bind_none]

end SoraSwap.RedemptionPostedExamples
