/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedPostedExamples
import SoraSwap.SalePosted

/-!
A refused treasury transfer rolls back registration and mint. A retry
succeeds, a contribution buys 0.4 tokens for 0.5, then the sale closes
below its soft cap. The buyer recovers exactly the original principal.
-/
namespace SoraSwap.SalePostedExamples
open SalePosted (Manager State Ready Route step)
open SeedExamples (Item approve instantiate call selected allow)
open PostedHistory (lookup batch posted scan)
open MultiSigner (Step)
open SignerTimeline (Population)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def unit := 10^28
def amount := 5 * 10^27

def opening : Ledger.State 4 where
  policy a := if a = 10 then .closed else .absent
  supply a := if a = 10 then 10 * unit else 0
  balance a i := if a = 10 ∧ i = 0 then 10 * unit else 0

def terms : SaleIssuance.Terms 4 :=
  ⟨0,1,2,20,10,10 * unit,6 * unit,3 * unit,125 * 10^26,unit,5 * unit,10,20⟩

def manager : Manager 4 where
  address := "launchpad.sale_factory"
  factory := ⟨1,fun _ => terms,5⟩
  owner := 0
  executor := ⟨⟨10,20⟩,3,0,1,2⟩
  origin := opening
  collecting := true
  enabled := true
  duration := 100
  domain _ := "test"
  tick _ := 1
  identify raw := if raw = "example" then some 0 else if raw = "ticket" then some 1 else none
  name id := if id = 0 then "example" else "ticket"
  inverse := by
    intro raw id eq
    split at eq
    · cases eq; subst raw; rfl
    · split at eq
      · cases eq; subst raw; rfl
      · contradiction
  index _ := 0
  key _ _ := 1
  now t := if t.signature.root = Route.create.name then 0 else 1
  assetOps _ := true

def start : State 4 := ⟨opening,[],SaleLifecycle.Projection.empty,none,fun _ => none,0⟩

theorem ready : Ready manager start := by
  have backed : Ledger.Backed opening := by
    intro a
    by_cases h : a = 10
    · subst a; decide +kernel
    · simp [opening,h]; rfl
  have initial : SalePair.Projection.History manager.executor manager.factory opening opening
      [] SaleLifecycle.Projection.empty none := .init rfl
  exact ⟨backed,SalePayout.start (initial.safe backed),fun _ => initial,_,.init⟩

def create : Item :=
  ⟨approve "launchpad.sale_factory" "create_token_sale" Route.create.signature.params
    [("sale","example"),("owning_domain","test"),("sale_asset","sale"),("payment_asset","base"),
     ("treasury","treasury"),("initial_supply","10"),("claim_inventory","6"),
     ("seed_inventory","3"),("unit_price","1.25"),("soft_cap","1"),
     ("hard_cap","5"),("claim_start_slot","10"),("claim_end_slot","20")]
    [.register (.param "sale_asset"),
     .mint (.param "sale_asset") (.fixed 1) (.param "initial_supply"),
     .transfer (.param "sale_asset") (.fixed 1) (.param "treasury") (.quoted unit)],
    SaleIssuance.Projection.issue terms,
    ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def buy : Item :=
  ⟨approve "launchpad.sale_factory" "contribute_recorded" Route.buy.signature.params
    [("sale","example"),("allocation","ticket"),("payment_amount","0.5")]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "payment_amount")],
    [⟨10,.transfer 0 1 amount⟩],
    ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def refund : Item :=
  ⟨approve "launchpad.sale_factory" "refund_allocation" Route.refund.signature.params
    [("allocation","ticket")] [.transfer (.fixed 10) (.fixed 1) .authority (.quoted amount)],
    [⟨10,.transfer 1 0 amount⟩],
    ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def items := [create,buy,refund]
def policy := SeedExamples.policy items

def launch :=
  let x := call create
  let p := AssetAccess.Plan.both (.write .register) (.both (.write .mint) (.write .transfer))
  {x with inv := {x.inv with entry := {x.inv.entry with plan := p}}}

def deny : Ledger.Admit 4 := fun _ op => match op.action with
  | .transfer .. => false
  | _ => true

def denied := {launch with inv := {launch.inv with auth := deny}}
def pay := call buy
def recover := call refund

theorem picked :
    lookup policy (batch launch) = some create.approval ∧
    lookup policy (batch pay) = some buy.approval ∧
    lookup policy (batch recover) = some refund.approval := by
  have distinct : (policy.approvals.map SeedExamples.method).Nodup := by decide +kernel
  exact ⟨selected (items := items) (i := create) distinct (.head _),
    selected (items := items) (i := buy) distinct (.tail _ (.head _)),
    selected (items := items) (i := refund) distinct (.tail _ (.tail _ (.head _)))⟩

def created := SalePosted.issued start 0 0
  ⟨Ledger.commit allow opening launch.inv.ops,Launchpad.initial (6 * unit) (3 * unit),10 * unit⟩

def paid := ((SalePosted.prepare manager created 0 1 (.buy 0 1 amount)).map SalePosted.Plan.out).getD created

theorem steps :
    step policy manager start (batch launch) = some created ∧
    step policy manager created (batch pay) = some paid ∧
    step policy manager paid (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

def history (p : Population) : List (Step p 4) := [.invoke denied,.invoke launch,.invoke pay]

theorem rollback :
    (Ledger.run deny opening (launch.inv.ops.take 2)).isSome = true ∧
    Ledger.run deny opening launch.inv.ops = none ∧
    Ledger.commit deny opening launch.inv.ops = opening := ⟨rfl,rfl,rfl⟩

theorem replay (p : Population) :
    scan (step policy manager) start (posted start.ledger (history p)) = some paid ∧
    MultiSigner.ledger start.ledger (history p) = paid.ledger := by
  have all : posted start.ledger (history p) = [batch launch,batch pay] := rfl
  refine ⟨?_,rfl⟩
  simp only [all,scan,steps.1,steps.2.1,Option.bind_some]

theorem checked (p : Population) : SalePosted.Checked policy manager start (history p) paid :=
  SalePosted.verified ready (replay p).1

theorem balances :
    paid.ledger.supply 20 = 10 * unit ∧ paid.ledger.policy 20 = .closed ∧
    paid.ledger.balance 20 1 = 9 * unit ∧ paid.ledger.balance 20 2 = unit ∧
    paid.ledger.balance 10 1 = amount ∧ paid.ledger.balance 10 0 = 10 * unit - amount ∧
    (paid.sales.sale 0).sold = 4 * 10^27 ∧ (paid.sales.sale 0).raised = amount :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem duplicate (p : Population) :
    (Ledger.run allow paid.ledger pay.inv.ops).isSome = true ∧
    scan (step policy manager) start (posted start.ledger (history p ++ [.invoke pay])) = none := by
  have all : posted start.ledger (history p ++ [.invoke pay]) = [batch launch,batch pay,batch pay] := rfl
  refine ⟨rfl,?_⟩
  simp only [all,scan,steps.1,steps.2.1,steps.2.2,Option.bind_some,Option.bind_none]

theorem changed_terms :
    step policy {manager with domain := fun _ => "other"} start (batch launch) = none ∧
    step policy {manager with factory :=
      {manager.factory with terms := fun _ => {terms with price := unit}}} start (batch launch) = none ∧
    step policy {manager with assetOps := fun _ => false} created (batch pay) = none := by
  simp only [step,picked.1,picked.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl⟩

def closed : State 4 :=
  {paid with
    sales := SaleLifecycle.Projection.closeAt (SaleCustody.Projection.config manager.factory) 10
      paid.sales (paid.sales.table.index 0)
    slot := 10}

def release := {manager with collecting := false, now := fun _ => 11}

theorem release_ready (p : Population) : Ready release closed := by
  have before := (checked p).closing.ready
  have close : SaleLifecycle.Projection.request (SaleCustody.Projection.config manager.factory)
      10 0 0 true paid.sales = some closed.sales := rfl
  have trace := SalePair.Projection.History.close (before.collection rfl) close
  exact ⟨before.backed,SalePayout.start (trace.safe before.backed),by intro impossible; contradiction,before.allocations⟩

def returned := ((SalePosted.prepare release closed 0 11 (.pay 1 true)).map SalePosted.Plan.out).getD closed

theorem distribution :
    (closed.sales.sale 0).phase = .refundable ∧
    step policy release closed (batch recover) = some returned ∧
    returned.ledger.balance 10 0 = 10 * unit ∧ returned.ledger.balance 10 1 = 0 ∧
    step policy release returned (batch recover) = none := by
  simp only [step,picked.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def refunds (p : Population) : List (Step p 4) := [.invoke recover]

theorem restored (p : Population) :
    scan (step policy release) closed (posted closed.ledger (refunds p)) = some returned := by
  have all : posted closed.ledger (refunds p) = [batch recover] := rfl
  simp only [all,scan,distribution.2.1,Option.bind_some]

theorem paid_once (p : Population) : SalePosted.Checked policy release closed (refunds p) returned :=
  SalePosted.verified (release_ready p) (restored p)

/-!
A successful sale has one buyer, who also owns the sale and receives
the treasury residual. The buyer pays 1.25 for one token. The owner
deposits the residual into the two inventories before activation. At the
midpoint half a token vests. Withdrawal must leave the other half backed.
-/
namespace Distribution

def price := 125 * 10^26
def collect := {manager with factory := {manager.factory with terms := fun _ => {terms with treasury := 0}}}

def registered := (SalePosted.prepare collect start 0 0 (.create 0)).get (by rfl)
def purchase := (SalePosted.prepare collect registered.out 0 1 (.buy 0 1 price)).get (by rfl)
def closed : State 4 :=
  {purchase.out with
    sales := SaleLifecycle.Projection.closeAt (SaleCustody.Projection.config collect.factory) 10
      purchase.out.sales (purchase.out.sales.table.index 0)
    slot := 10}

def distribute : Manager 4 :=
  {collect with
    collecting := false
    now := fun t => if t.signature.root = Route.claim.name then 15 else
      if t.signature.root = Route.withdraw.name then 16 else 11}

theorem initial : Ready distribute closed := by
  have collecting : Ready collect start := by
    have setup : SalePair.Projection.History collect.executor collect.factory opening opening
        [] SaleLifecycle.Projection.empty none := .init rfl
    exact ⟨ready.backed,SalePayout.start (setup.safe ready.backed),fun _ => setup,_,.init⟩
  have paid := purchase.effect.preserved (registered.effect.preserved collecting)
  have close : SaleLifecycle.Projection.request (SaleCustody.Projection.config collect.factory)
      10 0 0 true purchase.out.sales = some closed.sales := rfl
  have trace := SalePair.Projection.History.close (paid.collection rfl) close
  exact ⟨paid.backed,SalePayout.start (trace.safe paid.backed),by intro h; contradiction,paid.allocations⟩

def seeds : Item :=
  ⟨approve "launchpad.sale_factory" "deposit_seed_inventory" Route.seeds.signature.params
    [("sale","example"),("amount","0.5")]
    [.transfer (.fixed 20) .authority (.fixed 1) (.param "amount")],
    [⟨20,.transfer 0 1 amount⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩
def claims : Item :=
  ⟨approve "launchpad.sale_factory" "deposit_claim_inventory" Route.claims.signature.params
    [("sale","example"),("amount","0.5")]
    [.transfer (.fixed 20) .authority (.fixed 1) (.param "amount")],
    [⟨20,.transfer 0 1 amount⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩
def claim : Item :=
  ⟨approve "launchpad.sale_factory" "claim_allocation" Route.claim.signature.params
    [("allocation","ticket")]
    [.transfer (.fixed 20) (.fixed 1) .authority (.quoted amount)],
    [⟨20,.transfer 1 0 amount⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩
def withdraw : Item :=
  ⟨approve "launchpad.sale_factory" "withdraw_inventory" Route.withdraw.signature.params
    [("sale","example")]
    [.transfer (.fixed 20) (.fixed 1) .authority (.quoted (7 * unit))],
    [⟨20,.transfer 1 0 (7 * unit)⟩],⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def items := [seeds,claims,claim,withdraw]
def policy := SeedExamples.policy items
def fundSeed := call seeds
def fundClaims := call claims
def vest := call claim
def release := call withdraw

theorem picked :
    lookup policy (batch fundSeed) = some seeds.approval ∧
    lookup policy (batch fundClaims) = some claims.approval ∧
    lookup policy (batch vest) = some claim.approval ∧
    lookup policy (batch release) = some withdraw.approval := by
  have distinct : (policy.approvals.map SeedExamples.method).Nodup := by decide +kernel
  exact ⟨selected (i := seeds) distinct (.head _),selected (i := claims) distinct (.tail _ (.head _)),
    selected (i := claim) distinct (.tail _ (.tail _ (.head _))),
    selected (i := withdraw) distinct (.tail _ (.tail _ (.tail _ (.head _))))⟩

def reserve := (SalePosted.prepare distribute closed 0 11 (.deposit 0 true amount)).get (by rfl)
def topped := (SalePosted.prepare distribute reserve.out 0 11 (.deposit 0 false amount)).get (by rfl)
def funding (p : Population) : List (Step p 4) := [.invoke fundSeed,.invoke fundClaims]

theorem deposits :
    (closed.sales.sale 0).phase = .ready 15 ∧
    step policy distribute closed (batch fundSeed) = some reserve.out ∧
    step policy distribute reserve.out (batch fundClaims) = some topped.out ∧
    (topped.out.sales.sale 0).inventory = 6*unit + amount ∧
    (topped.out.sales.sale 0).seed = 3*unit + amount ∧
    topped.out.ledger.balance 20 1 = 10*unit ∧
    step policy distribute topped.out (batch vest) = none := by
  simp only [step,picked.1,picked.2.1,picked.2.2.1,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem funded (p : Population) :
    SalePosted.Checked policy distribute closed (funding p) topped.out := by
  apply SalePosted.verified initial
  have two : posted closed.ledger (funding p) = [batch fundSeed,batch fundClaims] := rfl
  simp only [two,scan,deposits.2.1,deposits.2.2.1,Option.bind_some]

/-- The two windows meet at block twelve. The factory stages one
payment token and two sale tokens, then pays 0.25 to the treasury. -/
def launch : SeedPosted.Manager 4 :=
  {SeedPostedExamples.manager with
    factory := distribute.factory
    names := topped.out.names
    identify := distribute.identify
    name := distribute.name
    inverse := distribute.inverse
    now := fun _ => 12
    executor := 3
    vault := 2
    first := by decide
    second := by decide
    isolated := by decide
    allowedExecutor := 3
    positionOwner := 3
    protectedFunds := fun _ => 0}

def stage : SeedPosted.State 4 :=
  ⟨topped.out.ledger,11,topped.out.sales,fun _ => none,⟨0,0,0,0⟩,fun _ => 0,
    SeedPostedExamples.side,SeedPostedExamples.side⟩

theorem staged (p : Population) : SeedPosted.Ready launch stage := by
  have pool := (funded p).closing.ready.pool
  have blank (a) : opening.balance a 1 = 0 := by simp [opening]
  have zero (k) : stage.sales.table.index k = 0 := by
    change (if k = 0 then 0 else if k = 0 then 1 else if k = 0 then 1 else 0) = 0
    split <;> simp_all
  refine ⟨⟨pool.unique,pool.backed,pool.rows,?_⟩,
    ⟨⟨⟨?_,?_⟩,?_,?_⟩,by decide,?_⟩,
    ⟨⟨SeedPostedExamples.bin,SeedPostedExamples.bin,rfl,rfl⟩,rfl,rfl⟩⟩
  · intro coin
    change topped.out.ledger.balance coin distribute.factory.account = _
    rw [pool.balance]
    change opening.balance coin 1 + _ = 0 + _
    rw [blank]
    rfl
  · intro j h
    change CoverScan.Valid 0 j at h
    unfold CoverScan.Valid at h; omega
  · intro j h; exact False.elim (h (zero j))
  · intro j h; exact False.elim (h (zero j))
  · intro j
    by_cases eq : j = 0
    · subst j; exact (pool.rows 0 (by decide)).2
    · change Launchpad.Valid _ (if j = 0 then _ else
        if j = 0 then _ else if j = 0 then _ else if j = 0 then _ else
        if j = 0 then _ else Launchpad.initial 0 0)
      simp only [eq,ite_false]
      exact (Launchpad.accounting (.start 0 0)).1
  · intro j
    rw [zero]
    change 0 ≠ 0 ↔ j ∈ [0] ∧ _
    simp only [List.mem_singleton]
    constructor
    · intro h; contradiction
    · rintro ⟨rfl,h⟩
      have phase : (stage.sales.sale 0).phase = .ready 15 := rfl
      rw [phase] at h; contradiction

def seed : Item :=
  ⟨approve "launchpad.sale_factory" "seed_liquidity" SeedPosted.Route.seed.signature.params
    [("sale","example")]
    [.transfer (.fixed 10) (.fixed 1) (.fixed 3) (.quoted unit),
     .transfer (.fixed 20) (.fixed 1) (.fixed 3) (.quoted (2*unit)),
     .transfer (.fixed 10) (.fixed 3) (.fixed 2) (.quoted unit),
     .transfer (.fixed 20) (.fixed 3) (.fixed 2) (.quoted (2*unit)),
     .transfer (.fixed 10) (.fixed 1) .authority (.quoted (unit/4))],
    [⟨10,.transfer 1 3 unit⟩,⟨20,.transfer 1 3 (2*unit)⟩,⟨10,.transfer 3 2 unit⟩,
     ⟨20,.transfer 3 2 (2*unit)⟩,⟨10,.transfer 1 0 (unit/4)⟩],
    ⟨rfl,by decide,by simp [approve,AssetPermitExamples.request]⟩,
    by rw [instantiate] <;> decide +kernel⟩

def execute := SeedPostedExamples.invoke seed SeedPostedExamples.salePlan
def config := SeedExamples.policy [seed]
def activated := SeedPosted.activation stage 12 0 stage.sales (SeedPosted.order launch unit (2*unit))
  SeedPostedExamples.mint (Ledger.commit allow stage.ledger execute.inv.ops)

private theorem attached {α β : Type} {o : Option α} {x : α}
    (eq : o = some x) (f : {y // o = some y} → Option β) :
    o.attach.bind f = f ⟨x,eq⟩ := by subst o; rfl

theorem execution :
    SeedPosted.step config launch stage (batch execute) = some activated := by
  have selected : lookup config (batch execute) = some seed.approval :=
    SeedExamples.selected (items := [seed]) (i := seed) (by decide +kernel) (.head _)
  have who : SeedPosted.owner launch stage 0 0 := by decide +kernel
  have amounts : launch.plans 0 = some (unit,2*unit) := rfl
  have first : SeedPosted.stage launch stage 0 0 12 none = some stage.sales := rfl
  have permit : SaleActivation.Projection.permit (launch.factory.terms 0)
      ((SeedPosted.extra stage.sales 0 ((none : Option Nat).getD 0)).sale 0)
      (SeedPosted.path launch 0 12) (SeedPosted.order launch unit (2*unit)) := rfl
  have price : Liquidity.Projection.accept (SeedPosted.order launch unit (2*unit))
      stage.base.reserve stage.quote.reserve stage.base.total = some SeedPostedExamples.mint :=
    SeedPostedExamples.price.1
  have choice : SeedPosted.plan launch stage 0 12 (.sale 0 none) =
      some ⟨_,.sale who amounts first permit price⟩ := by
    simp only [SeedPosted.plan,dite_eq_left who,Option.bind_eq_bind,attached amounts,
      attached first,dite_eq_left permit,attached price]
  simp only [SeedPosted.step,selected,Option.bind_eq_bind,Option.bind_some]
  change (SeedPosted.plan launch stage 0 12 (.sale 0 none)).bind _ = _
  rw [choice]; rfl

theorem seeded (p : Population) :
    SeedPosted.Checked config launch stage ([.invoke execute] : List (Step p 4)) activated := by
  apply SeedPosted.verified (staged p)
  have yes : posted stage.ledger ([.invoke execute] : List (Step p 4)) = [batch execute] := rfl
  simp only [yes,scan,execution,Option.bind_some]

def opened := {topped.out with ledger := activated.ledger,sales := activated.sales,slot := 12}

theorem unlocked (p : Population) : Ready distribute opened := by
  have prior := (funded p).closing.ready
  have next := (seeded p).closing.ready.pool
  refine ⟨prior.backed,⟨next.unique,next.backed,next.rows,?_⟩,by intro h; contradiction,prior.allocations⟩
  intro a
  have blank : opening.balance a 1 = 0 := by simp [opening]
  change activated.ledger.balance a launch.factory.account = opening.balance a 1 + _
  rw [next.balance,blank]
  rfl

def claimed := (SalePosted.prepare distribute opened 0 15 (.pay 1 false)).get (by rfl)
def withdrawn := (SalePosted.prepare distribute claimed.out 0 16 (.withdraw 0)).get (by rfl)
def releases (p : Population) : List (Step p 4) := [.invoke vest,.invoke release]

theorem receipts :
    (opened.sales.sale 0).phase = .seeded ∧ opened.ledger.balance 10 0 = 9*unit ∧
    opened.ledger.balance 20 2 = 2*unit ∧ activated.totals.shares = 3*unit ∧
    step policy distribute opened (batch vest) = some claimed.out ∧
    claimed.out.ledger.balance 20 0 = amount ∧ (claimed.out.sales.sale 0).claimed = amount ∧
    step policy distribute claimed.out (batch release) = some withdrawn.out ∧
    withdrawn.out.ledger.balance 20 0 = 7*unit + amount ∧
    withdrawn.out.ledger.balance 20 1 = amount ∧
    (withdrawn.out.sales.sale 0).inventory = amount ∧
    (withdrawn.out.sales.sale 0).seed = 0 := by
  simp only [step,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem protected_claims (p : Population) :
    SalePosted.Checked policy distribute opened (releases p) withdrawn.out ∧
    (Ledger.run allow claimed.out.ledger vest.inv.ops).isSome = true ∧
    step policy distribute claimed.out (batch vest) = none ∧
    step policy distribute withdrawn.out (batch release) = none := by
  refine ⟨SalePosted.verified (unlocked p) ?_,rfl,?_⟩
  · have yes : posted opened.ledger (releases p) = [batch vest,batch release] := rfl
    simp only [yes,scan,receipts.2.2.2.2.1,receipts.2.2.2.2.2.2.2.1,Option.bind_some]
  · simp only [step,picked.2.2.1,picked.2.2.2,Option.bind_eq_bind,Option.bind_some]
    exact ⟨rfl,rfl⟩

end Distribution
end SoraSwap.SalePostedExamples
