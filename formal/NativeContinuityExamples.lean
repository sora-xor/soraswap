/- SPDX-License-Identifier: Apache-2.0 -/
import NativeContinuity
import SoraSwap.N3xContinuityExamples
import SoraSwap.SwapPostedExamples
import SoraSwap.VaultPostedExamples
import SoraSwap.EscrowPostedExamples
import SoraSwap.FarmPostedExamples
import SoraSwap.OperatorPostedExamples
import SoraSwap.MarginPostedExamples
import SoraSwap.RedemptionPostedExamples
import SoraSwap.ReferralPostedExamples
import SoraSwap.LiquidityPostedExamples
import SoraSwap.AuctionPostedExamples
import SoraSwap.BridgePostedExamples
import SoraSwap.TwammPostedExamples
import SoraSwap.OptionsPostedExamples
import SoraSwap.PerpsPostedExamples
import SoraSwap.SalePostedExamples
import SoraSwap.SeedPostedExamples

/-!
Check the product windows on actual captures of the synthetic call lists.
The n3x list includes untagged outside transfers. These fixtures supply
neither signer observations nor native handlers. They exercise only the
continuity decision and its state preconditions.
-/
namespace SoraSwap.NativeContinuityExamples
open NativeContinuity (Window check payments Continuous continuous actual)
open NativeInput (capture)
open SignerAudit (inputs)
open SignerTimeline (Population)
open MultiSigner (Call Step)
open PostedHistory (posted scan batch)

def empty (name : String) (role : AssetAccess.Role) : Call 3 :=
  ⟨⟨⟨name,true,role,.none⟩,fun _ _ => true,[]⟩,none⟩

/-- A call with no transfers can invalidate a window while leaving all
    posted payments unchanged. -/
private theorem boundary {p : Population} (d : PostedHistory.Policy 3)
    (w : Window 3) (s : Ledger.State 3) (xs : List (Step p 3)) (name : String)
    (role : AssetAccess.Role) (bad : w.allowed (empty name role).inv.entry = false) :
    let ns := capture s (inputs (.invoke (empty name role) :: xs))
    payments ns = payments (capture s (inputs xs)) ∧ check d w ns = false := by
  change (payments (.invoke (empty name role).inv.entry none [] :: capture s (inputs xs)) = _) ∧
    check d w (.invoke (empty name role).inv.entry none [] :: capture s (inputs xs)) = false
  exact ⟨rfl,by simp [check,NativeContinuity.gate,bad]⟩

namespace Basket
open N3xContinuityExamples (hub start history policy paid stale replay refuses_stale)
open N3xIntentExamples (cfg opening)

def window (h : N3xContinuity.Hub 3) := Window.hub h start SwapPostedExamples.pool.snapshot
def notices (p : Population) := capture opening (inputs (history p))

theorem accepted (p : Population) :
    check policy (window hub) (notices p) = true ∧
    Continuous policy (window hub) opening (history p) := by
  obtain ⟨u,first,rest,_⟩ := (replay p).1.every [] (history p) rfl
  cases first
  have ok : scan (N3xContinuity.step policy hub) start (posted opening (history p)) = some paid := rest
  have pass : check policy (window hub) (notices p) = true := by
    simp only [check,window,notices,NativeContinuity.calls,actual,ok]
    simp only [history,MultiSigner.invocations,List.filterMap_cons,List.filterMap_nil]
    decide +kernel
  have initial : (window hub).initial opening :=
    N3xExecution.start (c := cfg) (l := opening) rfl (fun _ => rfl)
  exact ⟨pass,continuous initial pass⟩

theorem stale_book (p : Population) :
    check policy (window stale) (notices p) = false := by
  simp only [check,window,notices,actual,refuses_stale.2.2.2 p,Option.isSome_none,Bool.and_false]

def tolerance := empty "n3x.n3x_hub.set_target_tolerance_bps" .assetOps

theorem tolerance_change (p : Population) :
    let ns := capture opening (inputs (.invoke tolerance :: history p))
    payments ns = payments (notices p) ∧ check policy (window hub) ns = false :=
  boundary policy (window hub) opening (history p) _ .assetOps (by decide +kernel)

end Basket

namespace Swaps
open SwapPostedExamples (pool calls book rolled_back router directCall)
open SwapContinuityExamples (opening before policy route swap stale sound)

def window (d : SwapPosted.Pool 3) := Window.swaps d opening N3xContinuityExamples.hub.quote
def notices (p : Population) := capture opening.ledger (inputs (calls p))

theorem accepted (p : Population) :
    check book (window pool) (notices p) = true ∧
    Continuous book (window pool) opening.ledger (calls p) := by
  have ok := (SwapPostedExamples.accepted p).1
  unfold SwapPostedExamples.replay at ok
  have pass : check book (window pool) (notices p) = true := by
    simp only [check,window,notices,NativeContinuity.calls,actual,ok]
    rfl
  exact ⟨pass,continuous (show (window pool).initial opening.ledger from ⟨sound,rfl⟩) pass⟩

def governor := empty "dlmm.dlmm_pool.native_range_governor_tick" .admin

theorem governor_call (p : Population) :
    let ns := capture opening.ledger (inputs (.invoke governor :: calls p))
    payments ns = payments (notices p) ∧ check book (window pool) ns = false :=
  boundary book (window pool) opening.ledger (calls p) _ .admin (by decide +kernel)

def old : SwapPosted.Pool 3 := {pool with snapshot := (policy before).venue}

private theorem unwrap {s z : SwapHistory.State 3} {b : PostedHistory.Batch 3}
    {x : SwapContinuity.Item 3}
    (tag : b.tag = some (x.key,x.request)) (name : b.name = x.name) (order : b.ops = x.ops)
    (ok : SwapPosted.step book old s b = some z) :
    SwapContinuity.step (policy before) s x = some z := by
  obtain ⟨a,lookup,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨k,req,bound,_,issued⟩ := PostedHistory.lookup_iff.mp lookup
  have same : SwapPosted.item b a = x := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (bound.symm.trans tag))
    rw [SwapPosted.item,name,order,issued.record.2.1,issued.record.2.2]
  obtain ⟨r,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rw [same] at rest
    exact rest
  · contradiction

/-- Both swaps have the same output even with the old reserves, so the
    second quote on its own cannot detect the stale snapshot. -/
theorem stale_reserves (p : Population) : check book (window old) (notices p) = false := by
  apply Bool.eq_false_iff.mpr
  simp only [check,window,notices,actual,(rolled_back p).2.2]
  intro h
  obtain ⟨z,ok⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp h).2
  obtain ⟨u,one,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,two,_⟩ := Option.bind_eq_some_iff.mp rest
  have first := unwrap (x := route) (b := batch router) rfl rfl rfl one
  have second := unwrap (x := swap) (b := batch directCall) rfl rfl rfl two
  have done : SwapContinuity.run (policy before) opening [route,swap] = some v := by
    simp [SwapContinuity.run,first,second]
  rw [stale.2.2.2] at done
  cases done

end Swaps

namespace Vaults
open VaultPostedExamples (manager start opening history policy pay replay duplicate initial)

def window := Window.vault (manager 7) start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture opening (inputs (history p))) = true ∧
    Continuous policy window opening (history p) := by
  have pass : check policy window (capture opening (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial opening from ⟨⟨initial,fun _ _ => rfl⟩,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window (capture opening (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem delay_change (p : Population) :
    let control := empty "vaults.manager.set_redeem_delay" .admin
    let ns := capture opening (inputs (.invoke control :: history p))
    payments ns = payments (capture opening (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window opening (history p) _ .admin (by decide +kernel)

end Vaults

namespace Farms
open FarmPostedExamples (manager start history policy opening first deposit failed pay moves refusals replay)

def window := Window.farm (manager 7) start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture opening (inputs (history p))) = true ∧
    Continuous policy window opening (history p) := by
  have pass : check policy window (capture opening (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial opening from ⟨FarmPosted.initial _ _,rfl⟩) pass⟩

/-- Supply a grant that also admits the duplicate payment at the new balance. -/
def retry := PostedExamples.call FarmPostedExamples.claim

theorem repeated (p : Population) :
    let xs : List (Step p 3) :=
      [.invoke first,.invoke deposit,.invoke failed,.invoke pay,.invoke retry]
    check policy window (capture opening (inputs xs)) = false := by
  let xs : List (Step p 3) :=
    [.invoke first,.invoke deposit,.invoke failed,.invoke pay,.invoke retry]
  have list : posted opening xs = [batch first,batch deposit,batch pay,batch pay] := rfl
  change check policy window (capture opening (inputs xs)) = false
  simp only [check,window,actual,list,scan,moves.1,moves.2.1,moves.2.2.1,
    refusals.2.2.2.2.1,Option.bind_some,Option.bind_none,Option.isSome_none,Bool.and_false]

theorem sync (p : Population) :
    let control := empty "farms.farm.sync_slot" .entry
    let ns := capture opening (inputs (.invoke control :: history p))
    payments ns = payments (capture opening (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window opening (history p) _ .entry (by decide +kernel)

end Farms

namespace Referrals
open ReferralPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.referral manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem binding (p : Population) :
    let control := empty "referral.registry.bind_member" .entry
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .entry (by decide +kernel)

end Referrals

namespace Services
open OperatorPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.services manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem unbond (p : Population) :
    let control := empty "operators.registry.request_unbond" .assetOps
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .assetOps (by decide +kernel)

end Services

namespace Conditional
open EscrowPostedExamples.Conditional (manager start history policy ready replay duplicate)

def window := Window.escrow manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke EscrowPostedExamples.Conditional.exit]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem other_venue (p : Population) :
    let control := empty "intents.settlement_router.open_intent" .assetOps
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .assetOps (by decide +kernel)

end Conditional

namespace Intents
open EscrowPostedExamples.Intent (manager start history policy ready replay duplicate pay)

def window := Window.escrow manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem other_venue (p : Population) :
    let control := empty "escrow.conditional_escrow.accept_escrow" .assetOps
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .assetOps (by decide +kernel)

end Intents

namespace Margins
open MarginPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.margin manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem penalty (p : Population) :
    let control := empty "margin.portfolio_margin.set_liquidation_penalty" .admin
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .admin (by decide +kernel)

/-- Even though the ledger is unchanged, zero collateral does not
    imply unchanged account state. -/
theorem silent (p : Population) :
    let e := empty MarginPosted.Route.liquidate.name .assetOps
    let ns := capture start.ledger (inputs ([.invoke e] : List (Step p 3)))
    payments ns = [] ∧ ns.all (NativeContinuity.gate window) = true ∧ check policy window ns = false :=
  ⟨rfl,rfl,rfl⟩

end Margins

namespace Redemptions
open RedemptionPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.redemption manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem accepted (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem delay (p : Population) :
    let control := empty "rwa.market.set_settlement_window" .admin
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  boundary policy window start.ledger (history p) _ .admin (by decide +kernel)

end Redemptions

namespace LiquidityPool
open LiquidityPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.liquidity manager start N3xContinuityExamples.hub.quote

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary (p : Population) :
    let control := empty "dlmm.dlmm_pool.native_range_governor_tick" .admin
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  NativeContinuityExamples.boundary policy window start.ledger (history p) _ .admin (by decide +kernel)

end LiquidityPool

namespace Auctions
open AuctionPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.auction manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary (p : Population) :
    let control := empty "batch_amm.epoch_auction.close_epoch" .entry
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  NativeContinuityExamples.boundary policy window start.ledger (history p) _ .entry (by decide +kernel)

open AuctionPostedExamples (active opened orders initial active_steps fund refund)

def trading := Window.auction active opened SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem cancelled (p : Population) :
    Continuous policy trading opened.ledger (orders p) ∧
    window.allowed fund.inv.entry = false ∧ trading.allowed pay.inv.entry = false := by
  refine ⟨continuous (show trading.initial opened.ledger from ⟨initial,rfl⟩) ?_,rfl,rfl⟩
  have ok : posted opened.ledger (orders p) = [batch fund,batch refund] := rfl
  simp only [check,trading,NativeContinuity.calls,actual,ok,scan,active_steps.1,active_steps.2.1,
    Option.bind_some]
  rfl

end Auctions

namespace LocalBridge
open BridgePostedExamples (manager start policy ready lock pay steps)

def window := Window.bridge manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

def history (p : Population) : List (Step p 3) := [.invoke lock,.invoke pay]

theorem same (p : Population) :
    posted start.ledger (history p) = posted start.ledger (BridgePostedExamples.history p) := rfl

/-- A refused release and a successful release back to the vault both
    produce empty notices. Preserve the boundary even on a refusal. -/
theorem denied (p : Population) :
    check policy window (capture start.ledger (inputs (BridgePostedExamples.history p))) = false := by
  have unseen : (capture start.ledger (inputs (BridgePostedExamples.history p))).all
      NativeContinuity.bridgeVisible = false := rfl
  simp [check,window,unseen]

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,same,(BridgePostedExamples.replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window
      (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  have again : posted start.ledger (history p ++ [.invoke pay]) =
      posted start.ledger (BridgePostedExamples.history p ++ [.invoke pay]) := rfl
  simp [check,window,actual,again,(BridgePostedExamples.duplicate p).2]

theorem boundary (p : Population) :
    let control := empty "bridge.sccp_bridge.pause_route" .entry
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  NativeContinuityExamples.boundary policy window start.ledger (history p) _ .entry (by decide +kernel)

open BridgePostedExamples (listing listAsset)

def listings := Window.bridge listing start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem registered (p : Population) :
    Continuous policy listings start.ledger ([.invoke listAsset] : List (Step p 3)) ∧
    window.allowed listAsset.inv.entry = false ∧ listings.allowed pay.inv.entry = false := by
  refine ⟨continuous (show listings.initial start.ledger from ⟨ready,rfl⟩) ?_,rfl,rfl⟩
  have one : posted start.ledger ([.invoke listAsset] : List (Step p 3)) = [batch listAsset] := rfl
  simp only [check,listings,NativeContinuity.calls,actual,one,scan,steps.2.2,Option.bind_some]
  rfl

theorem empty :
    listings.allowed listAsset.inv.entry = true ∧ window.allowed pay.inv.entry = true ∧
    check policy listings [.invoke listAsset.inv.entry listAsset.tag []] = false ∧
    check policy window [.invoke pay.inv.entry pay.tag []] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end LocalBridge

namespace Hooks
open TwammPostedExamples (manager start history policy ready replay duplicate twice swap deniedRouter fund)

def window := Window.twamm manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window (capture start.ledger (inputs (twice p))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary (p : Population) :
    let control := empty "dlmm_hooks.hook_manager.configure_twamm_limits" .admin
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  NativeContinuityExamples.boundary policy window start.ledger (history p) _ .admin (by decide +kernel)

theorem denied (p : Population) :
    check policy window (capture start.ledger (inputs ([.invoke fund,.invoke deniedRouter] : List (Step p 3)))) = false := by
  have unseen : (capture start.ledger (inputs ([.invoke fund,.invoke deniedRouter] : List (Step p 3)))).all
      NativeContinuity.twammVisible = false := rfl
  simp [check,window,unseen]

theorem silent : window.allowed swap.inv.entry = true ∧
    check policy window [.invoke swap.inv.entry swap.tag []] = false := ⟨rfl,rfl⟩

end Hooks

namespace Derivatives
open OptionsPostedExamples (manager start history policy ready replay duplicate pay retry)

def window := Window.options manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary (p : Population) :
    let control := empty "options.factory.configure_oracle_authority" .admin
    let ns := capture start.ledger (inputs (.invoke control :: history p))
    payments ns = payments (capture start.ledger (inputs (history p))) ∧ check policy window ns = false :=
  NativeContinuityExamples.boundary policy window start.ledger (history p) _ .admin (by decide +kernel)

theorem denied (p : Population) :
    check policy window (capture start.ledger (inputs (retry p))) = false := by
  have unseen : (capture start.ledger (inputs (retry p))).all
      NativeContinuity.optionsVisible = false := rfl
  simp [check,window,unseen]

theorem silent :
    [OptionsPosted.Route.sync,.close,.shout,.outperformance,.expired].all (fun r =>
      let role := if r = .sync then AssetAccess.Role.admin else .assetOps
      let e := (empty r.name role).inv.entry
      window.allowed e && !(check policy window [.invoke e none []])) = true := by
  rfl

end Derivatives

namespace Perpetuals
open PerpsPostedExamples (manager start history policy ready replay duplicate pay)

def window := Window.perps manager start SwapPostedExamples.pool.snapshot N3xContinuityExamples.hub.quote

theorem interval (p : Population) :
    check policy window (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy window start.ledger (history p) := by
  have pass : check policy window (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show window.initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy window (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem silent :
    [PerpsPosted.Route.close,.modify,.tick,.liquidate].all (fun r =>
      let e := (empty r.name .assetOps).inv.entry
      window.allowed e && !(check policy window [.invoke e none []])) = true := by
  rfl

theorem rollback (p : Population) :
    let x := PerpsPostedExamples.denied
    let u := PerpsPostedExamples.waiting
    let w := Window.perps PerpsPostedExamples.later u SwapPostedExamples.pool.snapshot
      N3xContinuityExamples.hub.quote
    let ns := capture u.ledger (inputs ([.invoke x] : List (Step p 3)))
    payments ns = [] ∧ check policy w ns = false := ⟨rfl,rfl⟩

end Perpetuals

namespace Sales
open SalePostedExamples (manager start history policy ready replay duplicate pay closed release
  release_ready refunds restored)
variable (venue : AssetIntent.Ticket → SwapIntent.Venue 4)
  (hub : AssetIntent.Ticket → N3xIntent.Snapshot 4)

def window := Window.sales manager start venue hub

theorem interval (p : Population) :
    check policy (window venue hub) (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy (window venue hub) start.ledger (history p) := by
  have pass : check policy (window venue hub) (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show (window venue hub).initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy (window venue hub) (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary :
    check policy (window venue hub)
      [.invoke ⟨"launchpad.sale_factory.close_sale",true,.entry,.none⟩ none []] = false ∧
    check policy (window venue hub) [.invoke SalePostedExamples.recover.inv.entry none []] = false :=
  ⟨rfl,rfl⟩

theorem refund (p : Population) :
    let w := Window.sales release closed venue hub
    check policy w (capture closed.ledger (inputs (refunds p))) = true ∧
    Continuous policy w closed.ledger (refunds p) := by
  let w := Window.sales release closed venue hub
  have pass : check policy w (capture closed.ledger (inputs (refunds p))) = true := by
    simp only [check,w,NativeContinuity.calls,actual,restored p]
    rfl
  exact ⟨pass,continuous (show w.initial closed.ledger from ⟨release_ready p,rfl⟩) pass⟩

end Sales

namespace Seeds
open SeedPostedExamples (manager start history policy ready replay duplicate pay)
variable (venue : AssetIntent.Ticket → SwapIntent.Venue 4)
  (hub : AssetIntent.Ticket → N3xIntent.Snapshot 4)

def window := Window.seeds manager start venue hub

theorem interval (p : Population) :
    check policy (window venue hub) (capture start.ledger (inputs (history p))) = true ∧
    Continuous policy (window venue hub) start.ledger (history p) := by
  have pass : check policy (window venue hub) (capture start.ledger (inputs (history p))) = true := by
    simp only [check,window,NativeContinuity.calls,actual,(replay p).1]
    rfl
  exact ⟨pass,continuous (show (window venue hub).initial start.ledger from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    check policy (window venue hub) (capture start.ledger (inputs (history p ++ [.invoke pay]))) = false := by
  simp [check,window,actual,(duplicate p).2]

theorem boundary :
    check policy (window venue hub)
      [.invoke ⟨SeedPosted.Route.executor.name,true,.assetOps,.none⟩ none []] = false ∧
    check policy (window venue hub)
      [.invoke ⟨SalePosted.Route.withdraw.name,true,.assetOps,.none⟩ none []] = false := ⟨rfl,rfl⟩

end Seeds

namespace Executor
open SeedPostedExamples.Direct (manager start policy pay paid ready steps checked opening)
variable (venue : AssetIntent.Ticket → SwapIntent.Venue 4)
  (hub : AssetIntent.Ticket → N3xIntent.Snapshot 4)

def window := Window.seeds manager start venue hub

theorem interval (p : Population) :
    let xs : List (Step p 4) := [.invoke pay]
    check policy (window venue hub) (capture opening (inputs xs)) = true ∧
    Continuous policy (window venue hub) opening xs := by
  let xs : List (Step p 4) := [.invoke pay]
  have run : scan (SeedPosted.step policy manager) start (posted opening xs) = some paid := by
    have one : posted opening xs = [batch pay] := rfl
    simp only [one,scan,steps.1,Option.bind_some]
  have pass : check policy (window venue hub) (capture opening (inputs xs)) = true := by
    simp only [check,window,NativeContinuity.calls,actual,run]
    rfl
  exact ⟨pass,continuous (show (window venue hub).initial opening from ⟨ready,rfl⟩) pass⟩

theorem repeated (p : Population) :
    let xs : List (Step p 4) := [.invoke pay,.invoke pay]
    check policy (window venue hub) (capture opening (inputs xs)) = false := by
  simp [check,window,actual,(checked p).2.2.2.2]

end Executor

/-- Count distinct public writers covered by a stateful interval against
    the entire source-checked asset ABI. -/
def covered := N3xIntent.routes.map N3xIntent.Route.name ++
  SwapIntent.routes.map SwapIntent.Route.name ++
  CoverPosted.routes.map CoverPosted.Route.name ++
  VaultPosted.routes.map VaultPosted.Route.name ++
  FarmPosted.routes.map FarmJournal.Method.name ++
  EscrowPosted.routes.map EscrowPosted.Route.name ++
  OperatorPosted.routes.map OperatorPosted.Route.name ++
  MarginPosted.routes.map MarginPosted.Route.name ++
  RedemptionPosted.routes.map RedemptionPosted.Route.name ++
  LiquidityPosted.routes.map LiquidityPosted.Route.name ++
  AuctionPosted.routes.map AuctionPosted.Route.name ++
  BridgePosted.routes.map BridgePosted.Route.name ++
  TwammPosted.routes.map TwammPosted.Route.name ++
  OptionsPosted.routes.map OptionsPosted.Route.name ++
  PerpsPosted.routes.map PerpsPosted.Route.name ++
  SalePosted.routes.map SalePosted.Route.name ++
  SeedPosted.routes.map SeedPosted.Route.name ++
  ReferralPosted.routes.map ReferralPosted.Route.name
def writers := AssetSignatures.all.map AssetABI.Signature.root
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem count : covered.Nodup ∧ covered.length = 87 ∧
    writers.Nodup ∧ writers.length = 87 ∧ covered.all writers.contains = true ∧
    (writers.filter (fun name => !covered.contains name)).length = 0 := by
  decide +kernel

/-- Every public asset signature has a route, and every route is public.
    Individual products require their own initial states and boundaries. -/
theorem complete (name : String) : name ∈ covered ↔ name ∈ writers := by
  obtain ⟨_,_,_,_,inside,outside⟩ := count
  constructor
  · intro member
    exact List.contains_iff_mem.mp (List.all_eq_true.mp inside name member)
  · intro member
    apply Classical.byContradiction
    intro absent
    have hit : name ∈ writers.filter (fun x => !covered.contains x) :=
      List.mem_filter.mpr ⟨member,by simp [absent]⟩
    rw [List.length_eq_zero_iff.mp outside] at hit
    contradiction

end SoraSwap.NativeContinuityExamples
