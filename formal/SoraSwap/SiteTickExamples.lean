/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteAgreement
import SoraSwap.TickReconciliationExamples
import SoraSwap.WriterExample

/-!
Use the projected TWAMM tick, the generated operand bindings and
the synthetic two-fill book. The two orders consume different inputs.
A queue check can distinguish their order but cannot set the output
price. The final check recovers the batch from a synthetic request
and the indexed book using a single rule.
-/
namespace SoraSwap.SiteTickExamples
open AssetBindings (all)
open AssetPermitExamples (resolve)
open AssetPath (Site)
open SiteTick (accepts queue tags take)
open AmountRoute (root)
open SiteMachine (consume)
open TwammPostedExamples (tick swap picked policy)
open TickReconciliationExamples (venue booked closed large small ops unit)
open SwapIntentExamples (amount received)
open SiteCandidates (candidates search)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

def body := AssetRoutes.«dlmm_hooks.hook_manager.native_twamm_tick»
def ticket := tick.approval.ticket

/-- The resolver supplies slot and amount evidence at the first
    instruction of each group, at offsets zero and four. -/
def resolved : AssetInstruction.Resolution 3 :=
  {resolve with
    storage := {resolve.storage with
      imported := fun addr target =>
        if addr = "dlmm_hooks.hook_manager" ∧ target = "dlmm.dlmm_router" then some target
        else resolve.storage.imported addr target
      subject := fun addr => match addr with
        | "dlmm_hooks.hook_manager" => some 2
        | "dlmm.dlmm_router" => some 0
        | _ => none
      accountAt := fun addr key =>
        if addr = "dlmm.dlmm_router" ∧ key = "RouterContractAccount" then some 0
        else resolve.storage.accountAt addr key
      observed := fun _ addr label i =>
        if addr = "dlmm_hooks.hook_manager" ∧ label = "scan.twamm_slot" then
          match i with
          | 0 => some (.integer 1)
          | 4 => some (.integer 2)
          | _ => none
        else none
      amountAt := fun _ addr key a i =>
        if addr = "dlmm_hooks.hook_manager" then
          match i,key,a with
          | 0,"TwammOrderBySlot",.integer 1 => some (some (.name "7"))
          | 4,"TwammOrderBySlot",.integer 2 => some (some (.name "8"))
          | 0,"TwammOrderSliceIn",.name "7"
          | 0,"TwammOrderRemainingIn",.name "7" => some (some (.quantity amount))
          | 4,"TwammOrderSliceIn",.name "8"
          | 4,"TwammOrderRemainingIn",.name "8" => some (some (.quantity unit))
          | _,_,_ => none
        else none}}

def rule : AssetPath.Rule := ⟨swap.inv.entry,body⟩
def context : SiteCandidates.Context 3 :=
  ⟨policy.network,policy.users,resolved,[rule.entry],[rule],all,
    fun _ => SwapContinuityExamples.before,fun _ => WriterExample.hub,fun _ => some ⟨venue,booked⟩⟩

def outer := ["dlmm.dlmm_router.route_swap_impl#0","dlmm.dlmm_router.route_exact_in_base#0",
              "dlmm_hooks.hook_manager.settle_twamm_slice#0",root]

def pool (i : Nat) : Site :=
  ⟨["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString i,"dlmm.dlmm_pool.swap_direction#0",
    "dlmm.dlmm_pool.swap_exact_in_base#0"] ++ outer,0,.transfer⟩

def sites : List Site := [⟨outer,0,.transfer⟩,pool 0,pool 1,⟨outer,1,.transfer⟩]
def verify := accepts all resolved ticket root body
def drain := consume (take all resolved ticket) root body

/-- Increase the output on both outgoing legs of the first route. -/
def changed := (Flows.route 10 11 2 0 1 amount (received + 1) : List (Ledger.Op 3)) ++ small

theorem aligned :
    ticket.signature.root = root ∧ AmountRoute.labels all sites = tags large ∧
    AssetAlignment.align all resolved ticket (sites ++ sites) ops = true ∧
    verify [] = true ∧ verify ops = true ∧ verify changed = true := by
  decide +kernel

theorem rejected :
    AmountRoute.check (tags (small ++ large)) (small ++ large) = true ∧
    verify (small ++ large) = false ∧ verify (large ++ large) = false ∧
    verify large.dropLast = false ∧ drain (queue 0 large (tags large).reverse) = false ∧
    drain (queue 4 large (tags large)) = false ∧
    verify (changed.take 3 ++ ops.drop 3) = false := by
  decide +kernel

/-- Reversing the two fills preserves the closing ledger, but no
    aligned word supports this reversal at the given slot observations. -/
theorem order :
    Ledger.run venue.market.auth booked.ledger (small ++ large) = some closed.ledger ∧
    (∃ w, AssetPath.Runs root body w ∧ AssetAlignment.align all resolved ticket w ops = true) ∧
    ¬ ∃ w, AssetPath.Runs root body w ∧
      AssetAlignment.align all resolved ticket w (small ++ large) = true := by
  refine ⟨TickReconciliationExamples.same_ledger,
    (SiteTick.exact root body aligned.1).mp aligned.2.2.2.2.1,?_⟩
  intro seen
  have ok : verify (small ++ large) = true := (SiteTick.exact root body aligned.1).mpr seen
  rw [rejected.2.1] at ok
  contradiction

theorem quoted : SourceBatch.tickPlan context.tick ticket = some ops := by
  rfl

theorem searchExact : search context ticket rule = [ops] := by
  have pass : accepts context.functions context.resolve ticket rule.entry.name rule.body ops = true :=
    aligned.2.2.2.2.1
  rw [search,ite_eq_left aligned.1,quoted,Option.filter_some,ite_eq_left pass]
  rfl

private theorem singleton {e : SiteCandidates.Context 3} {k : Nat} {req : CanonicalRequest.Request}
    {t : AssetIntent.Ticket} {r : AssetPath.Rule} {xs : List (Ledger.Op 3)}
    (restored : WriterBody.restore e.users k req = some t)
    (valid : t.check e.network e.users AssetSignatures.all = true)
    (same : r.entry.name = t.signature.root) (table : e.table = [r]) (priced : search e t r = [xs]) :
    candidates e k req = [xs] := by
  simp only [candidates,restored,valid,ite_true,table,List.flatMap_cons,List.flatMap_nil,same,
    priced,List.append_nil]
  rfl

theorem exactBatch : candidates context 0 ticket.request = [ops] := by
  have found := PostedHistory.lookup_iff.mp picked.2.1
  have decoded : WriterBody.restore context.users 0 ticket.request = some ticket :=
    WriterBody.restored (req := ⟨ticket.request,tick.accepted⟩) found rfl
  obtain ⟨_,_,_,_,issued⟩ := found
  have valid : ticket.check context.network context.users AssetSignatures.all = true :=
    AssetIntent.check_iff.mpr issued.valid
  exact singleton decoded valid rfl rfl searchExact

/-- Alignment accepts the paired change, while pricing rules it out. -/
theorem onlyPriced :
    SiteAgreement.recover context 0 ticket.request = some ops ∧
    verify changed = true ∧ changed ∉ candidates context 0 ticket.request := by
  rw [SiteAgreement.recover,exactBatch]
  exact ⟨rfl,aligned.2.2.2.2.2,by decide +kernel⟩

end SoraSwap.SiteTickExamples
