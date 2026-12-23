/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapContinuity
import SoraSwap.SwapIntentExamples

/-!
One synthetic bin with six quote units. A routed swap and then a direct
swap each spend 1.25 base and pay 2 quote. Both approvals price correctly
even from the opening snapshot, which is stale for the second swap.
-/
namespace SoraSwap.SwapContinuityExamples
open SwapContinuity
open SwapIntent (Venue Route Quote)
open SwapHistory (Market State swapped)
open SwapIntentExamples (amount received small routed routed_order direct)
open AssetPermitExamples (users network resolve swap_order singleton)
open AssetPermitQuotes (admit pool)
open AssetSignatures (all)
open AssetPermit (Approval Issued)
open BinCache.Projection (init ensure)

set_option exponentiation.threshold 512

def cash (asset : Nat) := if asset = 10 then 2 * amount else if asset = 11 then 3 * received else 0
def genesis : Ledger.State 3 :=
  ⟨fun a => if a = 10 ∨ a = 11 then .closed else .absent,
    cash,fun a i => if i = 0 then cash a else 0⟩

def market : Market 3 :=
  ⟨fun side => if side then 10 else 11,by decide,1,admit,genesis,[5],by simp,[5],fun _ h => h⟩

def blank : BinCache.Pool :=
  ⟨100000,5,161051 * 10^23,5,fun _ => none,0,fun _ => BinIndex.last,fun _ => BinIndex.last⟩
def cache := (ensure blank 5).getD blank

theorem cached : BinCache.Sound cache [5] := by
  have price : BinPrice.price 5 100000 = some (161051 * 10^23) :=
    (AssetPermitQuotes.bin 0).2
  have start : init 5 100000 = some blank := by rw [init,price]; rfl
  have add : ensure blank 5 = some cache := by
    unfold cache
    unfold ensure
    simp only [blank,price]
    rfl
  exact (BinCache.inserted (BinCache.initialized start) add).1

def seed : List (Ledger.Op 3) := [⟨11,.transfer 0 1 (3 * received)⟩]
def bin (v : Nat) : BinLedger.Bin := ⟨v,0,0,1,[⟨1,0,0⟩]⟩
def opening : State 3 :=
  ⟨cache,fun k side => if k = 5 then bin (if side then 0 else 3 * received) else BinLedger.empty,
    Ledger.commit admit genesis seed⟩

private theorem seeded (v : Nat) : BinLedger.Batch [] [bin v] v 0 := by
  have fresh : BinLedger.Batch [] [BinLedger.empty] 0 0 := .fresh (.start [])
  have slot := BinLedger.Batch.apply (l := []) (u := []) fresh (.register BinLedger.empty)
  have issue := BinLedger.Batch.apply (l := []) (u := []) slot
    (.add 0 0 0 0 [] ⟨0,0,0⟩ [] v 1 (by decide))
  simpa [bin,BinLedger.Updates.issue,BinLedger.Updates.increase,BinFees.replace,
    BinFees.settle,BinFees.scale_value] using issue

theorem sound : SwapHistory.Sound market opening := by
  refine ⟨cached,?_,?_⟩
  · intro side
    exact .commit (ops := seed) (user := 0) .start
      (seeded (if side then 0 else 3 * received)) (by decide) (by cases side <;> rfl) rfl
  · intro k hk
    have eq : k = 5 := List.mem_singleton.mp hk
    subst k
    rfl

def before : Venue 3 := ⟨pool (3 * received),market.asset,market.distinct,1,2⟩
def current : Venue 3 :=
  {before with pool := {before.pool with read := fun k =>
    {before.pool.read k with base := amount, quoteReserve := 2 * received}}}

def policy (second : Venue 3) : Policy 3 :=
  ⟨network,users,all,resolve,fun t => if t.signature.root = Route.router.name then before else second,
    [routed "1",direct],market⟩

def route : Item 3 :=
  ⟨Route.router.name,0,(routed "1").ticket.request,Flows.route 10 11 0 2 1 amount received⟩
def swap : Item 3 :=
  ⟨Route.pool.name,0,direct.ticket.request,IndexedSwap.transfers 10 11 0 1 0 amount received⟩

def middle := swapped opening before.pool amount (Ledger.commit admit opening.ledger route.ops)
def finish := swapped middle current.pool amount (Ledger.commit admit middle.ledger swap.ops)
def fill : Quote 3 := ⟨0,amount,small,amount,received⟩

private theorem distinct : route.request ≠ swap.request := by decide +kernel

-- Reduce the five numbers directly without a global equality instance.
private def numbers (q : Quote 3) := (q.trader,q.amount,q.minimum,q.used,q.paid)

private theorem priced {q : Option (Quote 3)}
    (eq : q.map numbers = some (numbers fill)) : q = some fill := by
  obtain ⟨⟨i,a,b,c,d⟩,rfl,same⟩ := Option.map_eq_some_iff.mp eq
  simp only [numbers,fill,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := same
  rfl

theorem first (second : Venue 3) : step (policy second) opening route = some middle := by
  have issued : Issued network users all resolve [routed "1",direct] 0 route.request route.ops
      (routed "1") := by
    obtain ⟨valid,lines⟩ := AssetPermit.compile_iff.mp ((singleton _).symm.trans routed_order.1)
    refine ⟨?_,valid,lines⟩
    have skip : AssetPermit.matchesRequest 0 route.request direct = false :=
      decide_eq_false (fun h => distinct h.2.symm)
    rw [List.filter_cons_of_pos (show AssetPermit.matchesRequest 0 route.request (routed "1") = true
      from decide_eq_true ⟨rfl,rfl⟩),List.filter_cons_of_neg (by rw [skip]; decide)]
    rfl
  have ready : agrees market opening before = true := by decide +kernel
  have quote : SwapIntent.price before .router users resolve (routed "1").ticket = some fill :=
    priced (by decide +kernel)
  exact step_iff.mpr ⟨_,.router,fill,⟨issued,rfl,rfl,ready,quote,rfl⟩,rfl,rfl⟩

theorem second : step (policy current) middle swap = some finish := by
  have issued : Issued network users all resolve [routed "1",direct] 0 swap.request swap.ops direct := by
    obtain ⟨valid,lines⟩ := AssetPermit.compile_iff.mp ((singleton _).symm.trans swap_order)
    refine ⟨?_,valid,lines⟩
    have skip : AssetPermit.matchesRequest 0 swap.request (routed "1") = false :=
      decide_eq_false (fun h => distinct h.2)
    rw [List.filter_cons_of_neg (by rw [skip]; decide),List.filter_cons_of_pos
      (show AssetPermit.matchesRequest 0 swap.request direct = true from decide_eq_true ⟨rfl,rfl⟩)]
    rfl
  have quote : SwapIntent.price current .pool users resolve direct.ticket = some fill :=
    priced (by decide +kernel)
  exact step_iff.mpr ⟨_,.pool,fill,⟨issued,rfl,rfl,by decide +kernel,quote,rfl⟩,rfl,rfl⟩

theorem consecutive :
    Checked (policy current) opening [route,swap] finish ∧
    (finish.inventory 5 true).reserve = 2 * amount ∧
    (finish.inventory 5 false).reserve = received ∧
    finish.ledger.balance 10 0 = 0 ∧ finish.ledger.balance 11 0 = 2 * received ∧
    finish.ledger.balance 10 1 = 2 * amount ∧ finish.ledger.balance 11 1 = received := by
  have ok : run (policy current) opening [route,swap] = some finish := by
    simp [run,first,second]
  exact ⟨verified sound ok,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem stale :
    SwapIntent.price before .pool users resolve direct.ticket = some fill ∧
    SwapIntent.instructions before .pool fill = swap.ops ∧
    Ledger.run admit middle.ledger swap.ops = some finish.ledger ∧
    run (policy before) opening [route,swap] = none := by
  refine ⟨priced (by decide +kernel),rfl,rfl,?_⟩
  have refused : step (policy before) middle swap = none := by
    cases h : step (policy before) middle swap with
    | none => rfl
    | some next =>
      obtain ⟨a,r,q,quote,_⟩ := step_iff.mp h
      have see := quote.current
      simp only [policy,ite_self] at see
      exact False.elim ((by decide +kernel : agrees market middle before ≠ true) see)
  simp [run,first,refused]

end SoraSwap.SwapContinuityExamples
