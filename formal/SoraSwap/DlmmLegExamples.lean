/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmLegBacking
import SoraSwap.DlmmPaymentExamples

/-! Principal cuts on the synthetic seed, swap and withdrawal, plus
a routed swap from the same funded bin. All quantities are in ledger
units. The requests are tagged test inputs. -/
namespace SoraSwap.DlmmLegExamples
open LiquidityPostedExamples (unit manager opening start fund swap pay funded traded paid history)
open DlmmPaymentExamples (issuance execution withdrawal settled)
open SwapIntentExamples (amount small received routed)
open SwapContinuityExamples (before current fill)
open PostedHistory (batch posted)
open DlmmLegCut (locate At)
open DlmmLegBacking (switched chosen Backing backed)
open FundingLedger (book)
open DlmmSeries (principal)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def batches := [batch fund,batch swap,batch pay]

theorem chain :
    DlmmSeries.Chain manager start batches [issuance,execution,withdrawal] paid :=
  .cons settled.1 (by decide +kernel) (.cons settled.2.1 (by decide +kernel)
    (.cons settled.2.2 (by decide +kernel) (.nil settled.2.2.after)))

/-- A rejected withdrawal and retry produce one posted withdrawal.
The shared boundaries belong to the next call, except at the final cut. -/
theorem cuts (p : SignerTimeline.Population) :
    posted opening (history p) = batches ∧ (principal batches).length = 5 ∧
    (List.range 7).map (locate batches) =
      [some (0,0),some (1,0),some (1,1),some (2,0),some (2,1),some (2,2),none] ∧
    locate (n := 3) [] 0 = none := by
  exact ⟨(LiquidityPostedExamples.rollback p).2.2.2,rfl,by decide +kernel,rfl⟩

def atCut (i : Nat) := book opening ((principal batches).take i)

theorem intermediate :
    atCut 2 = book funded.ledger (swap.inv.ops.take 1) ∧
    atCut 4 = book traded.ledger (pay.inv.ops.take 1) := by
  have funds := FundingJournal.available.mp (DlmmSeries.endpoints chain).2.2.2.enough
  have first : At batches 2 1 1 (batch swap) := ⟨rfl,rfl,by decide,.inl (by decide)⟩
  have second : At batches 4 2 1 (batch pay) := ⟨rfl,rfl,by decide,.inl (by decide)⟩
  have seed := settled.1.funding.journal
  have trade := FundingJournal.append seed settled.2.1.funding.journal
  constructor
  · exact (DlmmLegCut.localBook first funds).trans
      (congrArg (fun l => book l (swap.inv.ops.take 1)) seed.closed.symm)
  · exact (DlmmLegCut.localBook second funds).trans
      (congrArg (fun l => book l (pay.inv.ops.take 1)) trade.closed.symm)

theorem balances :
    (atCut 1).balance 11 1 = 10 * unit ∧
    (atCut 2).balance 10 0 = 0 ∧ (atCut 2).balance 10 1 = 2 * amount ∧
    (atCut 2).balance 11 0 = 0 ∧ (atCut 2).balance 11 1 = 10 * unit ∧
    (atCut 4).balance 10 0 = amount ∧ (atCut 4).balance 10 1 = amount ∧
    (atCut 4).balance 11 0 = received ∧ (atCut 4).balance 11 1 = 8 * unit ∧
    (atCut 5).balance 11 0 = 6 * unit ∧ (atCut 5).balance 11 1 = 4 * unit := by
  rw [intermediate.1,intermediate.2,
    DlmmLegBalances.ordinary (w := 0) settled.2.1 (.inr (.inl rfl)) 10 1,
    DlmmLegBalances.ordinary (w := 1) settled.2.2 (.inr (.inr (.inl rfl))) 11 1]
  decide +kernel

/-- Funding a bin with quote alone leaves the base side on the prior book. -/
theorem seeded :
    switched manager fund 1 true = false ∧ switched manager fund 1 false = true ∧
    Backing manager (chosen manager start funded fund 1 true) true
      ((atCut 1).balance 10 1) ((atCut 1).supply 10) ∧
    Backing manager (chosen manager start funded fund 1 false) false
      ((atCut 1).balance 11 1) ((atCut 1).supply 11) :=
  ⟨rfl,rfl,backed settled.1.prior true,backed settled.1.after false⟩

/-- Between the transfers, the base comes from the later book and the
quote from the earlier book. This also holds during the withdrawal. -/
theorem mixed :
    switched manager swap 1 true = true ∧ switched manager swap 1 false = false ∧
    switched manager pay 1 true = true ∧ switched manager pay 1 false = false ∧
    Backing manager (chosen manager funded traded swap 1 true) true
      ((atCut 2).balance 10 1) ((atCut 2).supply 10) ∧
    Backing manager (chosen manager funded traded swap 1 false) false
      ((atCut 2).balance 11 1) ((atCut 2).supply 11) ∧
    Backing manager (chosen manager traded paid pay 1 true) true
      ((atCut 4).balance 10 1) ((atCut 4).supply 10) ∧
    Backing manager (chosen manager traded paid pay 1 false) false
      ((atCut 4).balance 11 1) ((atCut 4).supply 11) :=
  ⟨rfl,rfl,rfl,rfl,backed settled.2.1.after true,backed settled.2.1.prior false,
    backed settled.2.2.after true,backed settled.2.2.prior false⟩

def forward : MultiSigner.Call 3 :=
  let x := SwapPostedExamples.router
  let transfer := AssetAccess.Plan.write .transfer
  let pool := AssetAccess.Plan.via SwapIntent.Route.poolBase.name (.both transfer transfer)
  let plan := AssetAccess.Plan.both transfer (.both pool transfer)
  {x with inv := {x.inv with auth := PostedExamples.allow,entry := {x.inv.entry with plan}}}

def routedState : LiquidityPosted.State 3 :=
  ⟨funded.market,SwapHistory.swapped funded.now before.pool amount
    (Ledger.commit PostedExamples.allow funded.ledger forward.inv.ops)⟩

def routedNotice : DlmmReturn.Notice 3 :=
  ⟨(routed "1").ticket,0,.swap true amount small true,received⟩

theorem routedPaid :
    DlmmPayment.Paid SwapPostedExamples.book manager funded routedState forward routedNotice := by
  obtain ⟨a,_,_,h,_⟩ := SwapContinuity.step_iff.mp (SwapContinuityExamples.first current)
  have eq := h.issued.unique (b := routed "1") (.head _) rfl rfl
  subst a
  have lookup : PostedHistory.lookup SwapPostedExamples.book (batch forward) = some (routed "1") :=
    PostedHistory.lookup_iff.mpr ⟨_,_,rfl,rfl,h.issued⟩
  have fixed : SwapPosted.Fixed (LiquidityPosted.pool manager funded) .router (routed "1").ticket :=
    by decide +kernel
  have name : SwapIntent.route (batch forward).name = some .router := rfl
  have body : SwapContinuity.step ((LiquidityPosted.pool manager funded).policy SwapPostedExamples.book)
      funded.now (SwapPosted.item (batch forward) (routed "1")) = some routedState.now := by
    have fresh : SwapContinuity.agrees funded.market funded.now before = true := by decide +kernel
    have price : SwapIntent.price before .router AssetPermitExamples.users AssetPermitExamples.resolve
        (routed "1").ticket = some fill := by
      apply Option.map_injective (f := fun (q : SwapIntent.Quote 3) => (q.trader,q.amount,q.minimum,q.used,q.paid))
        (by rintro ⟨a,b,c,d,e⟩ ⟨a',b',c',d',e'⟩ same; simp at same; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same; rfl)
      decide +kernel
    exact SwapContinuity.step_iff.mpr ⟨_,.router,fill,⟨h.issued,rfl,rfl,fresh,price,rfl⟩,rfl,rfl⟩
  have step : LiquidityPosted.step SwapPostedExamples.book manager funded (batch forward) =
      some routedState := by
    simp only [LiquidityPosted.step,SwapPosted.step,lookup,name,Option.bind_eq_bind,
      Option.bind_some,ite_eq_left fixed,body]
    rfl
  apply (DlmmPayment.accepted settled.1.after _).2
  simp only [DlmmPayment.bill,step,lookup,Option.bind_eq_bind,Option.bind_some]
  rfl

def routedCut (i : Nat) := book funded.ledger (forward.inv.ops.take i)

/-- The router sees each asset twice. For the vault and the trader
each asset appears only once. -/
theorem legs :
    DlmmGross.routed routedNotice = true ∧
    DlmmLegs.coins 2 forward.inv.ops = [10,10,11,11] ∧
    ¬ DlmmLegs.Ordinary manager routedNotice 2 ∧
    DlmmLegs.Shape forward.inv.ops 0 ∧ DlmmLegs.Shape forward.inv.ops 1 :=
  ⟨rfl,rfl,by unfold DlmmLegs.Ordinary; decide +kernel,
    DlmmLegs.shape routedPaid (.inr (.inl rfl)),
    DlmmLegs.shape routedPaid (.inr (.inr (.inl rfl)))⟩

theorem forwarding :
    (List.range 5).map (fun i => ((routedCut i).balance 10 2,(routedCut i).balance 11 2)) =
      [(0,0),(amount,0),(0,0),(0,received),(0,0)] ∧
    (∀ a i, FundingLedger.required (forward.inv.ops.take i) (.balance a 2) = 0) ∧
    ∀ a, routedState.ledger.balance a 2 = funded.ledger.balance a 2 := by
  refine ⟨?_,DlmmForwarding.required routedPaid legs.1,DlmmForwarding.returned routedPaid legs.1⟩
  have held (i a : Nat) : (routedCut i).balance a 2 =
      funded.ledger.balance a 2 + DlmmForwarding.inFlight manager.pool.market.asset routedNotice a i :=
    DlmmForwarding.balance routedPaid legs.1 a i
  simp only [held]
  decide +kernel

/-- Only the middle two routed transfers touch the vault. -/
theorem routedBacking :
    (List.range 5).map (fun i => (switched manager forward i true,switched manager forward i false)) =
      [(false,false),(false,false),(true,false),(true,true),(true,true)] ∧
    Backing manager (chosen manager funded routedState forward 2 true) true
      ((routedCut 2).balance 10 1) ((routedCut 2).supply 10) ∧
    Backing manager (chosen manager funded routedState forward 2 false) false
      ((routedCut 2).balance 11 1) ((routedCut 2).supply 11) :=
  ⟨by decide +kernel,backed routedPaid.after true,backed routedPaid.prior false⟩

end SoraSwap.DlmmLegExamples
