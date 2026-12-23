/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetAlignment
import SoraSwap.AssetBindings
import SoraSwap.AssetRoutes
import SoraSwap.SwapIntentExamples
import SoraSwap.N3xIntentExamples

/-!
Exercise the three approval checks together on synthetic requests and
snapshots. Use the generated route bodies, bindings and ABI. The small
entry plans here record only the operation kinds needed for these examples.
-/
namespace SoraSwap.AssetCheckedExamples
open AssetPath (Rule Site)
open AssetPermit (Approval)
open AssetPermitExamples (network users resolve run approve instantiate singleton)
open SwapIntentExamples (large amount received small routed)
open N3xIntentExamples (deposit units cfg ctx)
open AssetSignatures (all)

def router := SwapIntent.Route.router.name
def hub := N3xIntent.Route.deposit.name

def table : List Rule :=
  [⟨⟨router,true,.assetOps,.write .transfer⟩,AssetRoutes.«dlmm.dlmm_router.route_swap»⟩,
   ⟨⟨hub,true,.assetOps,.both (.write .transfer) (.write .mint)⟩,
     AssetRoutes.«n3x.n3x_hub.deposit_and_mint»⟩]

def routerStack := ["dlmm.dlmm_router.route_swap_impl#0",router]
def inner (i : Nat) : Site :=
  ⟨["dlmm.dlmm_pool.move_asset_if_needed#" ++ toString i,"dlmm.dlmm_pool.swap_direction#0",
    "dlmm.dlmm_pool.swap_exact_in_base#0"] ++ routerStack,0,.transfer⟩

def route (i j : Nat) : List Site :=
  [⟨routerStack,0,.transfer⟩,inner i,inner j,⟨routerStack,1,.transfer⟩]

def word (t : AssetIntent.Ticket) : List Site :=
  if t.signature.root = router then route 0 1 else
    [⟨[hub],0,.transfer⟩,⟨[hub],1,.transfer⟩,⟨[hub],2,.transfer⟩,⟨[hub],3,.mint⟩]

/-- Keep each decision visible to distinguish a path or operand mismatch
    from a disagreement with the model's computed payment. -/
def checks (a : Approval 3) :=
  (AssetAlignment.review network users all resolve table AssetBindings.all word a,
   SwapIntentExamples.accept large a,
   N3xIntentExamples.accept ⟨cfg,ctx,N3xExecution.Projection.emptyBook⟩ a)

theorem accepted :
    checks (routed "1") = (true,true,true) ∧
    checks (deposit 36) = (true,true,true) := by
  have ready := AssetPermit.compile_iff.mpr
    ⟨N3xIntentExamples.funded.issued.valid,N3xIntentExamples.funded.issued.issued⟩
  rw [checks,checks,SwapIntentExamples.quotes.2.2.2.2.1,N3xIntentExamples.funded.approved,
    AssetAlignment.review,AssetAlignment.review,ready,← singleton,SwapIntentExamples.routed_order.1]
  decide +kernel

/-- Preserve the signed request while proposing fixed amounts on both
    legs of each asset. The router still ends with the same balances. -/
def proposed (input output : Nat) : Approval 3 :=
  let t := (routed "1").ticket
  approve t.address t.method t.signature.params t.args
    [.transfer (.fixed 10) .authority (.fixed 2) (.quoted input),
     .transfer (.fixed 10) (.fixed 2) (.fixed 1) (.quoted input),
     .transfer (.fixed 11) (.fixed 1) (.fixed 2) (.quoted output),
     .transfer (.fixed 11) (.fixed 2) .authority (.quoted output)]

set_option exponentiation.threshold 512 in
theorem ordered (input output : Nat) :
    (proposed input output).ticket = (routed "1").ticket ∧
    run (proposed input output) = some (Flows.route 10 11 0 2 1 input output) := by
  refine ⟨rfl,?_⟩
  dsimp only [proposed]
  rw [instantiate]
  · rfl
  all_goals decide +kernel

-- The request and snapshot determine one quote. Compare alternative
-- instructions to that quote without reducing the pool again.
private theorem requote {a b : Approval 3} {xs ys : List (Ledger.Op 3)}
    (root : a.ticket.signature.root = SwapIntent.Route.router.name)
    (ok : SwapIntentExamples.accept large a = true) (first : run a = some xs)
    (same : b.ticket = a.ticket) (other : run b = some ys) :
    SwapIntentExamples.accept large b = decide (xs = ys) := by
  simp only [SwapIntentExamples.accept,SwapIntent.review,same,root,SwapIntent.named,
    ← singleton,first,other] at ok ⊢
  cases h : SwapIntent.price (SwapIntentExamples.venue large a.ticket) .router users resolve a.ticket with
  | none => simp [h] at ok
  | some q =>
    simp only [h,decide_eq_true_eq] at ok
    simp only [ok]

/-- An output of 1.9 meets the signed minimum, but the pool pays 2.
    Changing the input from 1.25 to 1 also violates a forwarded operand. -/
theorem router_amounts :
    checks (proposed amount received) = (true,true,true) ∧
    checks (proposed amount small) = (true,false,true) ∧
    checks (proposed (units 1) received) = (false,false,true) := by
  have quoted (x y : Nat) :=
    requote rfl SwapIntentExamples.quotes.2.2.2.2.1 SwapIntentExamples.routed_order.1
      (ordered x y).1 (ordered x y).2
  simp only [checks,AssetAlignment.review,quoted,← singleton,(ordered _ _).2]
  decide +kernel

/-- Reversing the nested calls fails both the configured account and
    asset checks and the independently checked route language. -/
theorem reversed :
    AssetAlignment.align AssetBindings.all resolve (routed "1").ticket (route 1 0)
      (Flows.route 10 11 0 2 1 amount received) = false ∧
    AssetAlignment.review network users all resolve table AssetBindings.all
      (fun _ => route 1 0) (routed "1") = false := by
  rw [AssetAlignment.review,← singleton,SwapIntentExamples.routed_order.1]
  decide +kernel

/-- The three deposit quantities are signed. The hub computes the mint. -/
theorem extra_mint :
    (deposit 37).ticket = (deposit 36).ticket ∧
    checks (deposit 37) = (true,true,false) := by
  have wrong : run (deposit 37) = some
      (N3xLedger.send cfg.hub 0 1 (units 10) (units 10) (units 20) ++ [⟨13,.mint 0 (units 37)⟩]) := by
    unfold deposit
    rw [instantiate] <;> decide +kernel
  refine ⟨rfl,?_⟩
  rw [checks,N3xIntentExamples.refused.1,AssetAlignment.review,← singleton,wrong]
  decide +kernel

end SoraSwap.AssetCheckedExamples
