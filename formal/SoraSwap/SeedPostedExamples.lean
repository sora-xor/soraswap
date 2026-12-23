/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedPosted
import SoraSwap.SeedExamples

/-!
Two sales share a factory and one executor position. The second must
close, top up the inventory, fund the bin and release treasury proceeds
atomically. A separate executor interval exhausts its free allowance.
-/
namespace SoraSwap.SeedPostedExamples
open SeedExamples (Item approve instantiate selected call allow)
open SeedPosted (Manager State Route step Ready activation order owner stage path extra)
open SaleLifecycle.Projection (Book addSale empty closeAt)
open SaleCustody.Projection (config)
open PostedHistory (posted lookup scan batch)
open MultiSigner (Step Call)
open SignerTimeline (Population)
open Liquidity.Projection (accept)
open AssetAccess (Plan)

set_option exponentiation.threshold 512
set_option maxHeartbeats 270000
set_option maxRecDepth 8192

def unit := 10 ^ 28
def terms : SaleIssuance.Terms 4 := ⟨0,1,0,20,10,0,unit,2*unit,3*unit,unit,3*unit,2,10⟩

def manager : Manager 4 where
  address := "launchpad.sale_factory"
  mode := .factory
  factory := ⟨1,fun _ => terms,4⟩
  names := [2,1]
  identify raw := if raw = "first" then some 1 else if raw = "second" then some 2 else none
  name j := if j = 1 then "first" else "second"
  inverse := by
    intro raw j eq
    split at eq
    · cases eq; exact Eq.symm (by assumption)
    · split at eq
      · cases eq; exact Eq.symm (by assumption)
      · contradiction
  plans _ := some (unit,2*unit)
  now _ := 3
  assetOps _ := true
  executor := 2
  vault := 3
  base := 10
  quote := 20
  distinct := by decide
  first := by decide
  second := by decide
  isolated := by decide
  paused := false
  allowedFactory := 1
  allowedExecutor := 2
  positionOwner := 2
  positionBin := 0
  initial := 0
  active := 0
  price := unit
  pips := 0
  baseTick := 1
  quoteTick := 1
  cap := 0
  positive := by decide
  tb := by decide
  tq := by decide
  fee := by decide
  protectedFunds a := if a = 10 ∨ a = 20 then 3*unit else 0
  otherBase := 0
  otherQuote := 0

def opening : Ledger.State 4 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 12*unit else if a = 20 then 15*unit else 0,
   fun a k => if (a = 10 ∨ a = 20) ∧ k = 1 then 12*unit else if a = 20 ∧ k = 0 then 3*unit else 0⟩

def openSale : Launchpad.Sale :=
  ⟨.collecting,[⟨3*unit,unit,0,0⟩],3*unit,unit,0,0,unit,2*unit⟩
def one := addSale empty 1 openSale
def closedSale := closeAt (config manager.factory) 2 one 1
def both := addSale closedSale 2 openSale
def side : Liquidity.Side := ⟨0,0,0,0,[],⟨0,0,0⟩,[]⟩
def start : State 4 :=
  ⟨opening,2,both,fun _ => none,⟨0,0,0,0⟩,fun a => if a = 10 ∨ a = 20 then 3*unit else 0,side,side⟩

theorem valid : Launchpad.Valid (3*unit) openSale :=
  ⟨rfl,rfl,rfl,rfl,Nat.le_refl _,by simp [openSale],fun _ => rfl,fun _ => rfl,by decide⟩

theorem indexed : SaleLifecycle.Indexed (config manager.factory) manager.names start.sales := by
  have prior : SaleLifecycle.Indexed (config manager.factory) [1] one :=
    SaleLifecycle.admit_sale SaleLifecycle.start (by simp) (by decide) valid rfl
  have closed : SaleLifecycle.Indexed (config manager.factory) [1] closedSale :=
    SaleLifecycle.indexed_request (now := 2) (id := 1) prior 0 true rfl
  exact SaleLifecycle.admit_sale closed (by decide) (by decide) valid rfl

theorem bin : BinLedger.Valid side.bin := (BinLedger.edit BinLedger.clean (.register _)).1

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro coin
    by_cases p : coin = 10
    · subst coin; decide +kernel
    by_cases t : coin = 20
    · subst coin; decide +kernel
    · simp [opening,p,t]; rfl
  refine ⟨⟨by decide,backed,fun j _ => ⟨rfl,indexed.sound.backing j⟩,?_⟩,
    indexed,⟨⟨bin,bin,rfl,rfl⟩,rfl,rfl⟩⟩
  intro coin
  by_cases p : coin = 10
  · subst coin; rfl
  by_cases t : coin = 20
  · subst coin; rfl
  simp [SeedPosted.buffer,start,SalePayout.dueFor,SalePayout.allocated,manager,terms,opening,p,t]

def stages : List (AssetInstruction.Instruction 4) :=
  [.transfer (.fixed 10) (.fixed 1) (.fixed 2) (.quoted unit),
   .transfer (.fixed 20) (.fixed 1) (.fixed 2) (.quoted (2*unit)),
   .transfer (.fixed 10) (.fixed 2) (.fixed 3) (.quoted unit),
   .transfer (.fixed 20) (.fixed 2) (.fixed 3) (.quoted (2*unit)),
   .transfer (.fixed 10) (.fixed 1) .authority (.quoted (2*unit))]

def legs : List (Ledger.Op 4) :=
  [⟨10,.transfer 1 2 unit⟩,⟨20,.transfer 1 2 (2*unit)⟩,⟨10,.transfer 2 3 unit⟩,
   ⟨20,.transfer 2 3 (2*unit)⟩,⟨10,.transfer 1 0 (2*unit)⟩]

def first : Item :=
  ⟨approve "launchpad.sale_factory" "seed_liquidity" Route.seed.signature.params
    [("sale","first")] stages,legs,⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩
def second : Item :=
  ⟨approve "launchpad.sale_factory" "finalize_sale_activation" Route.finalize.signature.params
    [("sale","second"),("claim_inventory_amount","1")]
    (.transfer (.fixed 20) .authority (.fixed 1) (.param "claim_inventory_amount") :: stages),
    ⟨20,.transfer 0 1 unit⟩ :: legs,⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def policy := SeedExamples.policy [first,second]
def pairPlan : Plan := .both (.write .transfer) (.write .transfer)
def execPlan : Plan := .both pairPlan (.via "dlmm.dlmm_pool.seed_launchpad_liquidity" pairPlan)
def salePlan : Plan := .both (.via "launchpad.liquidity_executor.executor_config" .none)
  (.both (.via "launchpad.liquidity_executor.seed_liquidity" execPlan) (.write .transfer))
def invoke (i : Item) (plan : Plan) (auth : Ledger.Admit 4 := allow) : Call 4 :=
  let x := call i auth
  {x with inv := {x.inv with entry := {x.inv.entry with plan}}}

def fund := invoke first salePlan
def pay := invoke second (.both (.write .transfer) salePlan)
def denied := invoke second (.both (.write .transfer) salePlan)
  (fun _ op => decide (Ledger.credit 0 op.action = 0))

theorem picked : lookup policy (batch fund) = some first.approval ∧
    lookup policy (batch pay) = some second.approval := by
  have distinct : (policy.approvals.map SeedExamples.method).Nodup := by decide +kernel
  exact ⟨selected (i := first) distinct (.head _),selected (i := second) distinct (.tail _ (.head _))⟩

def mint : Liquidity.Terms := ⟨3*unit,0,0⟩
def funded : State 4 := activation start 3 1 both (order manager unit (2*unit)) mint
  (Ledger.commit allow opening fund.inv.ops)
def finished : Book := closeAt (config manager.factory) 3 funded.sales 1
def paid : State 4 := activation funded 3 2 (extra finished 2 unit) (order manager unit (2*unit)) mint
  (Ledger.commit allow funded.ledger pay.inv.ops)

local instance termsEq (v w : Liquidity.Terms) : Decidable (v = w) := by
  exact decidable_of_iff (v.minted = w.minted ∧ v.fb = w.fb ∧ v.fq = w.fq) (by cases v; cases w; simp)

theorem price : accept (order manager unit (2*unit)) 0 0 0 = some mint ∧
    accept (order manager unit (2*unit)) unit (2*unit) (3*unit) = some mint := by
  have empty : Liquidity.Projection.terms (order manager unit (2*unit)) 0 0 0 = mint := by
    simp (config := {zeta := false}) only [Liquidity.Projection.terms,BinFees.value,BinFees.scale_value]
    decide +kernel
  have next : Liquidity.Projection.terms (order manager unit (2*unit)) unit (2*unit) (3*unit) = mint := by
    simp (config := {zeta := false}) only [Liquidity.Projection.terms,BinFees.value,BinFees.scale_value]
    decide +kernel
  simp only [accept,empty,next,BinFees.value,BinFees.scale_value]
  decide +kernel

private theorem attached {α β : Type} {o : Option α} {x : α}
    (eq : o = some x) (f : {y // o = some y} → Option β) :
    o.attach.bind f = f ⟨x,eq⟩ := by subst o; rfl

private theorem planned {c : Manager 4} {s : State 4} {actor : Fin 4} {now id u w : Nat}
    {claim : Option Nat} {before : Book} {m : Liquidity.Terms}
    (who : owner c s actor id)
    (amounts : c.plans id = some (u,w)) (prepared : stage c s id actor now claim = some before)
    (permitted : SaleActivation.Projection.permit (c.factory.terms id)
      ((extra before id (claim.getD 0)).sale id) (path c actor now) (order c u w))
    (priced : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m) :
    SeedPosted.plan c s actor now (.sale id claim) =
      some ⟨_,.sale who amounts prepared permitted priced⟩ := by
  simp only [SeedPosted.plan,dite_eq_left who,Option.bind_eq_bind,attached amounts,
    attached prepared,dite_eq_left permitted,attached priced]

theorem steps : step policy manager start (batch fund) = some funded ∧
    step policy manager funded (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with now := fun _ => 7} start (batch fund) = none := by
  have seed := planned (s := start) (id := 1) (now := 3) (actor := 0) (claim := none)
    (before := both) (by decide +kernel) rfl rfl rfl price.1
  have finish := planned (s := funded) (id := 2) (now := 3) (actor := 0) (claim := some unit)
    (before := finished) (by decide +kernel) rfl rfl rfl price.2
  simp only [step,picked.1,picked.2,Option.bind_eq_bind,Option.bind_some]
  refine ⟨?_,?_,rfl,rfl⟩
  · change (SeedPosted.plan manager start 0 3 (.sale 1 none)).bind _ = _
    rw [seed]; rfl
  · change (SeedPosted.plan manager funded 0 3 (.sale 2 (some unit))).bind _ = _
    rw [finish]; rfl

def history (p : Population) : List (Step p 4) := [.invoke fund,.invoke denied,.invoke pay]

theorem rollback (p : Population) :
    (Ledger.run denied.inv.auth funded.ledger (denied.inv.ops.take 5)).isSome = true ∧
    Ledger.run denied.inv.auth funded.ledger denied.inv.ops = none ∧
    Ledger.commit denied.inv.auth funded.ledger denied.inv.ops = funded.ledger ∧
    posted opening (history p) = [batch fund,batch pay] := ⟨rfl,rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  refine ⟨?_,rfl⟩
  change scan _ _ (posted opening _) = _
  simp only [(rollback p).2.2.2,scan,steps.1,steps.2.1,Option.bind_some]

theorem checked (p : Population) : SeedPosted.Checked policy manager start (history p) paid :=
  SeedPosted.verified ready (replay p).1

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted start.ledger (history p ++ [.invoke pay])) = none := by
  refine ⟨rfl,?_⟩
  rw [PostedHistory.append,(replay p).2,PostedHistory.scan_append,(replay p).1]
  have last : posted paid.ledger ([.invoke pay] : List (Step p 4)) = [batch pay] := rfl
  rw [last]
  simp only [Option.bind_some,scan,steps.2.2.1,Option.bind_none]

theorem totals : paid.totals.count = 2 ∧ paid.totals.shares = 6*unit ∧
    paid.base.current.shares = 6*unit ∧ paid.base.reserve = 2*unit ∧ paid.quote.reserve = 4*unit ∧
    paid.ledger.balance 10 0 = 4*unit ∧ paid.ledger.balance 20 1 = 9*unit ∧
    (paid.sales.sale 2).inventory = 2*unit ∧ paid.sales.table.count = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace Direct

def manager : Manager 4 :=
  {SeedPostedExamples.manager with
    address := "launchpad.liquidity_executor"
    mode := .executor
    factory := ⟨0,fun _ => {terms with factory := 0},4⟩
    names := []
    allowedFactory := 0
    first := by decide
    isolated := by decide}

def opening : Ledger.State 4 :=
  ⟨fun a => if a = 10 ∨ a = 20 then .closed else .absent,
   fun a => if a = 10 then 4*unit else if a = 20 then 5*unit else 0,
   fun a k => if k = 0 then (if a = 10 then 4*unit else if a = 20 then 5*unit else 0) else 0⟩

def start : State 4 :=
  ⟨opening,1,empty,fun _ => none,⟨0,0,0,0⟩,
    fun a => if a = 10 then unit else if a = 20 then 2*unit else 0,side,side⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro coin
    by_cases p : coin = 10
    · subst coin; decide +kernel
    by_cases t : coin = 20
    · subst coin; decide +kernel
    · simp [opening,p,t]; rfl
  refine ⟨⟨by decide,backed,by simp [manager],?_⟩,SaleLifecycle.start,⟨⟨bin,bin,rfl,rfl⟩,rfl,rfl⟩⟩
  intro coin
  by_cases p : coin = 10
  · subst coin; rfl
  by_cases t : coin = 20
  · subst coin; rfl
  simp [start,SeedPosted.buffer,manager,SeedPostedExamples.manager,opening,p,t]

def seed : Item :=
  ⟨approve "launchpad.liquidity_executor" "seed_liquidity" Route.executor.signature.params
    [("amount_in","1"),("min_out","2")]
    [.transfer (.fixed 10) .authority (.fixed 2) (.param "amount_in"),
     .transfer (.fixed 20) .authority (.fixed 2) (.param "min_out"),
     .transfer (.fixed 10) (.fixed 2) (.fixed 3) (.param "amount_in"),
     .transfer (.fixed 20) (.fixed 2) (.fixed 3) (.param "min_out")],
    [⟨10,.transfer 0 2 unit⟩,⟨20,.transfer 0 2 (2*unit)⟩,⟨10,.transfer 2 3 unit⟩,
     ⟨20,.transfer 2 3 (2*unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def policy := SeedExamples.policy [seed]
def pay := invoke seed execPlan
def paid := SeedPosted.standalone manager start 3 unit (2*unit) mint (Ledger.commit allow opening pay.inv.ops)

theorem steps : step policy manager start (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none ∧
    step policy {manager with allowedExecutor := 3} start (batch pay) = none := by
  have selected : lookup policy (batch pay) = some seed.approval :=
    SeedExamples.selected (items := [seed]) (i := seed) (by decide +kernel) (.head _)
  have permitted : (0 : Fin 4) = manager.factory.account ∧
      (unit ≤ start.free manager.base ∧ 2*unit ≤ start.free manager.quote) ∧
      Liquidity.Projection.route true true manager.executor manager.allowedExecutor manager.initial
        (order manager unit (2*unit)) := by decide +kernel
  have priced : accept (order manager unit (2*unit)) start.base.reserve start.quote.reserve start.base.total =
      some mint := price.1
  have plan : SeedPosted.plan manager start 0 3 (.direct unit (2*unit)) =
      some ⟨_,.direct permitted.1 permitted.2.1 permitted.2.2 priced⟩ := by
    simp only [SeedPosted.plan,dite_eq_left permitted,attached priced]
  simp only [step,selected,Option.bind_eq_bind,Option.bind_some]
  refine ⟨?_,rfl,rfl⟩
  · change (SeedPosted.plan manager start 0 3 (.direct unit (2*unit))).bind _ = _
    rw [plan]; rfl

theorem checked (p : Population) :
    SeedPosted.Checked policy manager start ([.invoke pay] : List (Step p 4)) paid ∧
    paid.ledger.balance 10 0 = 3*unit ∧ paid.ledger.balance 20 0 = 3*unit ∧
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted opening ([.invoke pay,.invoke pay] : List (Step p 4))) = none := by
  have first : posted opening ([.invoke pay] : List (Step p 4)) = [batch pay] := rfl
  have twice : posted opening ([.invoke pay,.invoke pay] : List (Step p 4)) = [batch pay,batch pay] := rfl
  refine ⟨SeedPosted.verified ready ?_,rfl,rfl,rfl,?_⟩
  · change scan _ _ (posted opening _) = _
    simp only [first,scan,steps.1,Option.bind_some]
  · simp only [twice,scan,steps.1,steps.2.1,Option.bind_some,Option.bind_none]

end Direct
end SoraSwap.SeedPostedExamples
