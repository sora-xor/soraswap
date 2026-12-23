/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.SaleTickets
import SoraSwap.SaleInventory

/-!
One factory and one executor pair. Collection and distribution have
different opening evidence. A close, seed, configuration change or
lifecycle tick separates intervals. The allocation journal is existential
proof data, never part of the verifier input.
-/
namespace SoraSwap.SalePosted
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)
open SaleCustody.Projection (Factory status row record)
open SalePair.Projection (Executor Pair purchase)
open SaleLifecycle.Projection (Book addSale)
open SalePayout.Projection (Request payout)
open SaleTickets.Projection (Table Row put select advance)
open SaleIssuance.Projection (issue create)
open SalePayout (Pool)
open SaleInventory.Projection (deposit)

variable {n : Nat}

structure Manager (n : Nat) where
  address : String
  factory : Factory n
  owner : Fin n
  executor : Executor n
  origin : Ledger.State n
  collecting : Bool
  enabled : Bool
  duration : Nat
  domain : Nat → String
  tick : Nat → Nat
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  index : Nat → Nat
  key : Nat → Nat → Nat
  now : Ticket → Nat
  assetOps : Ticket → Bool

structure State (n : Nat) where
  ledger : Ledger.State n
  names : List Nat
  sales : Book
  cache : Option Pair
  tickets : Table n
  slot : Nat

inductive Route
  | claim | buy | create | claims | seeds | refund | withdraw
  deriving DecidableEq

def Route.name : Route → String
  | .claim => "launchpad.sale_factory.claim_allocation"
  | .buy => "launchpad.sale_factory.contribute_recorded"
  | .create => "launchpad.sale_factory.create_token_sale"
  | .claims => "launchpad.sale_factory.deposit_claim_inventory"
  | .seeds => "launchpad.sale_factory.deposit_seed_inventory"
  | .refund => "launchpad.sale_factory.refund_allocation"
  | .withdraw => "launchpad.sale_factory.withdraw_inventory"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name, match r with
    | .claim | .refund => [⟨"allocation",.name⟩]
    | .buy => [⟨"sale",.name⟩,⟨"allocation",.name⟩,⟨"payment_amount",.quantity⟩]
    | .create => [⟨"sale",.name⟩,⟨"owning_domain",.domain⟩,⟨"sale_asset",.asset⟩,
        ⟨"payment_asset",.asset⟩,⟨"treasury",.account⟩,⟨"initial_supply",.quantity⟩,
        ⟨"claim_inventory",.quantity⟩,⟨"seed_inventory",.quantity⟩,⟨"unit_price",.decimal⟩,
        ⟨"soft_cap",.quantity⟩,⟨"hard_cap",.quantity⟩,⟨"claim_start_slot",.integer⟩,
        ⟨"claim_end_slot",.integer⟩]
    | .claims | .seeds => [⟨"sale",.name⟩,⟨"amount",.quantity⟩]
    | .withdraw => [⟨"sale",.name⟩]⟩

def routes : List Route := [.claim,.buy,.create,.claims,.seeds,.refund,.withdraw]
def route (name : String) := routes.find? fun r => decide (r.name = name)

def allowed (c : Manager n) (name : String) :=
  (route name).any fun r => (r == .buy || r == .create) == c.collecting

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "launchpad.sale_factory." &&
      s.root != "launchpad.sale_factory.finalize_sale_activation" &&
      s.root != "launchpad.sale_factory.seed_liquidity") =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Action where
  | create (id : Nat)
  | buy (id key paid : Nat)
  | deposit (id : Nat) (seed : Bool) (amount : Nat)
  | pay (key : Nat) (refund : Bool)
  | withdraw (id : Nat)

def identify (c : Manager n) (t : Ticket) (field : String) := (t.args.lookup field).bind c.identify
def account (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.account
def asset (ρ : Resolution n) (t : Ticket) (field : String) := (t.args.lookup field).bind ρ.asset
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def number (t : Ticket) (field : String) := (t.args.lookup field).bind CoverPosted.natural

def read (c : Manager n) (ρ : Resolution n) (t : Ticket) : Route → Option Action
  | .claim => do return .pay (← identify c t "allocation") false
  | .refund => do return .pay (← identify c t "allocation") true
  | .withdraw => do return .withdraw (← identify c t "sale")
  | .claims => do return .deposit (← identify c t "sale") false (← quantity t "amount")
  | .seeds => do return .deposit (← identify c t "sale") true (← quantity t "amount")
  | .buy => do
    return .buy (← identify c t "sale") (← identify c t "allocation")
      (← quantity t "payment_amount")
  | .create => do
    let id ← identify c t "sale"
    let u := c.factory.terms id
    if t.args.lookup "owning_domain" = some (c.domain id) ∧
        asset ρ t "sale_asset" = some u.token ∧ asset ρ t "payment_asset" = some u.payment ∧
        account ρ t "treasury" = some u.treasury ∧ quantity t "initial_supply" = some u.supply ∧
        quantity t "claim_inventory" = some u.claims ∧ quantity t "seed_inventory" = some u.seed ∧
        quantity t "unit_price" = some u.price ∧ quantity t "soft_cap" = some u.soft ∧
        quantity t "hard_cap" = some u.hard ∧ number t "claim_start_slot" = some u.start ∧
        number t "claim_end_slot" = some u.finish then return .create id
    else none

def Local (c : Manager n) (t : Ticket) (field : String) (id : Nat) : Prop :=
  t.args.lookup field = some (c.name id) ∧ c.identify (c.name id) = some id

variable {d : Policy n} {c : Manager n} {s v start z : State n} {x : MultiSigner.Call n}
  {a : Approval n} {actor : Fin n} {i : Action} {r : Route}
  {id key q now : Nat} {t : Ticket} {ρ : Resolution n}

theorem local_id {field : String} (ok : identify c t field = some id) : Local c t field id := by
  obtain ⟨raw,h,seen⟩ := Option.bind_eq_some_iff.mp ok
  exact ⟨by rwa [c.inverse raw id seen],by rwa [c.inverse raw id seen]⟩

def Fields (c : Manager n) (ρ : Resolution n) (t : Ticket) : Route → Action → Prop
  | .claim,.pay k false | .refund,.pay k true => Local c t "allocation" k
  | .withdraw,.withdraw id => Local c t "sale" id
  | .claims,.deposit id false q | .seeds,.deposit id true q =>
    Local c t "sale" id ∧ t.args.lookup "amount" = some (AssetNumber.magnitude q)
  | .buy,.buy id k paid =>
    Local c t "sale" id ∧ Local c t "allocation" k ∧
    t.args.lookup "payment_amount" = some (AssetNumber.magnitude paid)
  | .create,.create id =>
    let u := c.factory.terms id
    Local c t "sale" id ∧ t.args.lookup "owning_domain" = some (c.domain id) ∧
    asset ρ t "sale_asset" = some u.token ∧ asset ρ t "payment_asset" = some u.payment ∧
    account ρ t "treasury" = some u.treasury ∧ t.args.lookup "initial_supply" = some (AssetNumber.magnitude u.supply) ∧
    t.args.lookup "claim_inventory" = some (AssetNumber.magnitude u.claims) ∧
    t.args.lookup "seed_inventory" = some (AssetNumber.magnitude u.seed) ∧
    t.args.lookup "unit_price" = some (AssetNumber.magnitude u.price) ∧
    t.args.lookup "soft_cap" = some (AssetNumber.magnitude u.soft) ∧
    t.args.lookup "hard_cap" = some (AssetNumber.magnitude u.hard) ∧
    t.args.lookup "claim_start_slot" = some (u.start : Int).repr ∧
    t.args.lookup "claim_end_slot" = some (u.finish : Int).repr
  | _,_ => False

private theorem num {field : String} (ok : number t field = some q) :
    t.args.lookup field = some (q : Int).repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp (CoverPosted.natural_exact.mp parse)).2]

private theorem qty {field : String} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,found,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,raw⟩ := AssetNumber.quantity_exact parse
  rwa [raw]

theorem fields (ok : read c ρ t r = some i) : Fields c ρ t r i := by
  cases r with
  | claim | refund | withdraw =>
    obtain ⟨_,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact local_id h
  | claims | seeds =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,amount,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨local_id h,qty amount⟩
  | buy =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,k,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,amount,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨local_id h,local_id k,qty amount⟩
  | create =>
    obtain ⟨_,h,rest⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at rest
    split at rest
    · rename_i guards
      cases rest
      obtain ⟨dom,token,payment,treasury,supply,claims,seeds,price,soft,hard,first,last⟩ := guards
      exact ⟨local_id h,dom,token,payment,treasury,qty supply,qty claims,qty seeds,
        qty price,qty soft,qty hard,num first,num last⟩
    · contradiction

def allow : Ledger.Admit n := fun _ _ => true

def controls (c : Manager n) (actor : Fin n) (now : Nat) : SaleIssuance.Status n :=
  ⟨actor,c.enabled,false,now,c.duration,0⟩

def issued (s : State n) (id now : Nat) (u : SaleIssuance.State n) : State n :=
  {s with
    ledger := u.ledger, names := id :: s.names, sales := addSale s.sales id u.sale, slot := now}

def bought (c : Manager n) (s : State n) (actor : Fin n) (id key paid now : Nat)
    (u : SaleIssuance.State n) (pair : Pair) : State n :=
  ⟨u.ledger,s.names,record s.sales id u.sale,some pair,
    put s.tickets key (SaleTickets.Projection.issue (c.factory.terms id) id actor paid),now⟩

def written (s : State n) (id now : Nat) (l : Ledger.State n) (u : Launchpad.Sale) : State n :=
  {s with ledger := l, sales := record s.sales id u, slot := now}

def released (s : State n) (key now : Nat) (u : Row n) (refund : Bool) (q : Nat)
    (l : Ledger.State n) (sale : Launchpad.Sale) : State n :=
  {written s u.original.sale now l sale with tickets := put s.tickets key (advance u refund q)}

/-- The index counts from the oldest contribution. New contributions
    extend the head of the list, leaving every previous index unchanged. -/
def item (u : Row n) : Launchpad.Allocation :=
  ⟨u.original.paid,u.original.bought,u.claimed,if u.refunded then u.original.paid else 0⟩

def leftOf (s : State n) (u : Row n) (index : Nat) :=
  let xs := (s.sales.sale u.original.sale).book
  xs.take (xs.length - (index+1))

def rightOf (s : State n) (u : Row n) (index : Nat) :=
  let xs := (s.sales.sale u.original.sale).book
  xs.drop (xs.length - index)

def request (c : Manager n) (s : State n) (key : Nat) (u : Row n) (refund : Bool) :=
  select u (leftOf s u (c.index key)) (rightOf s u (c.index key)) refund

deriving instance DecidableEq for Launchpad.Allocation

def Located (c : Manager n) (s : State n) (key : Nat) (u : Row n) :=
  let id := u.original.sale
  let j := c.index key
  c.key id j = key ∧ (rightOf s u j).length = j ∧
    (s.sales.sale id).book = leftOf s u j ++ item u :: rightOf s u j

instance (c : Manager n) (s : State n) (k : Nat) (u : Row n) : Decidable (Located c s k u) := by
  unfold Located
  infer_instance

theorem Located.slot {u : Row n} (ok : Located c s key u) (refund : Bool) :
    SalePayout.Projection.lookup (s.sales.sale u.original.sale) (request c s key u refund) := by
  cases refund <;> exact ok.2.2

theorem Located.unique {u w : Row n} {j : Nat} (one : Located c s key u) (two : Located c z j w)
    (sale : u.original.sale = w.original.sale)
    (pos : (rightOf s u (c.index key)).length = (rightOf z w (c.index j)).length) : key = j := by
  rw [one.2.1,two.2.1] at pos
  exact one.1.symm.trans (by rw [sale,pos,two.1])

def Window (c : Manager n) (id : Nat) :=
  (c.factory.terms id).start < (c.factory.terms id).finish ∧ 0 < c.tick id

instance (c : Manager n) (id : Nat) : Decidable (Window c id) := by unfold Window; infer_instance

def leg (asset : Ledger.Asset) (src dst : Fin n) (q : Nat) : List (Ledger.Op n) :=
  [⟨asset,.transfer src dst q⟩]

def payoutOps (c : Manager n) (id : Nat) (actor : Fin n) (req : Request n) (q : Nat) :=
  let a := c.factory.terms id
  leg (SalePayout.Projection.asset a req) a.factory actor q

inductive Effect (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) :
    Action → State n → List (Ledger.Op n) → Prop where
  | create {id : Nat} {u : SaleIssuance.State n}
      (mode : c.collecting = true)
      (owner : actor = c.owner)
      (factory : (c.factory.terms id).factory = c.factory.account)
      (scale : c.tick id = 1)
      (ok : SaleIssuance.Projection.create (c.factory.terms id)
        (status (controls c actor now) s.names s.sales id) allow s.ledger = some u) :
      Effect c s actor now (.create id) (issued s id now u) (issue (c.factory.terms id))
  | buy {id key q : Nat} {u : SaleIssuance.State n} {p : Pair}
      (mode : c.collecting = true)
      (known : id ∈ s.names)
      (position : c.index key = (s.sales.sale id).book.length ∧ c.key id (c.index key) = key)
      (ok : purchase c.executor s.cache (c.factory.terms id) allow (row c.factory s.ledger s.sales id)
        actor c.enabled (s.tickets key).isNone now q = some (u,p)) :
      Effect c s actor now (.buy id key q) (bought c s actor id key q now u p)
        (leg (c.factory.terms id).payment actor (c.factory.terms id).factory q)
  | deposit {id q : Nat} {seed : Bool} {l : Ledger.State n} {sale : Launchpad.Sale}
      (mode : c.collecting = false)
      (known : id ∈ s.names)
      (ok : SaleInventory.Projection.deposit (c.factory.terms id) (s.sales.sale id) s.ledger allow
        actor seed q = some (l,sale)) :
      Effect c s actor now (.deposit id seed q) (written s id now l sale)
        (leg (c.factory.terms id).token actor (c.factory.terms id).factory q)
  | pay {key q : Nat} {refund : Bool} {u : Row n} {l : Ledger.State n} {sale : Launchpad.Sale}
      (mode : c.collecting = false)
      (found : s.tickets key = some u)
      (known : u.original.sale ∈ s.names)
      (located : Located c s key u)
      (window : Window c u.original.sale)
      (aligned : c.tick u.original.sale ∣ u.original.bought)
      (ok : payout (c.factory.terms u.original.sale) (s.sales.sale u.original.sale)
        s.ledger allow actor now (c.tick u.original.sale) (request c s key u refund) = some (l,sale,q)) :
      Effect c s actor now (.pay key refund) (released s key now u refund q l sale)
        (payoutOps c u.original.sale actor (request c s key u refund) q)
  | withdraw {id q : Nat} {l : Ledger.State n} {sale : Launchpad.Sale}
      (mode : c.collecting = false)
      (known : id ∈ s.names)
      (window : Window c id)
      (ok : payout (c.factory.terms id) (s.sales.sale id) s.ledger allow actor now (c.tick id)
        .withdraw = some (l,sale,q)) :
      Effect c s actor now (.withdraw id) (written s id now l sale) (payoutOps c id actor .withdraw q)

structure Plan (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) (i : Action) where
  out : State n
  ops : List (Ledger.Op n)
  effect : Effect c s actor now i out ops

def prepare (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) :
    (i : Action) → Option (Plan c s actor now i)
  | .create id => do
    let a := c.factory.terms id
    if ok : c.collecting = true ∧ actor = c.owner ∧ a.factory = c.factory.account ∧ c.tick id = 1 then
      let ⟨_,run⟩ ← (create a (status (controls c actor now) s.names s.sales id) allow s.ledger).attach
      return ⟨_,_,.create ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 run⟩
    else none
  | .buy id key q => do
    if ok : c.collecting = true ∧ id ∈ s.names ∧
        c.index key = (s.sales.sale id).book.length ∧ c.key id (c.index key) = key then
      let ⟨(_,_),run⟩ ← (purchase c.executor s.cache (c.factory.terms id) allow
        (row c.factory s.ledger s.sales id) actor c.enabled (s.tickets key).isNone now q).attach
      return ⟨_,_,.buy ok.1 ok.2.1 ok.2.2 run⟩
    else none
  | .deposit id seed q => do
    if ok : c.collecting = false ∧ id ∈ s.names then
      let ⟨(_,_),run⟩ ← (deposit (c.factory.terms id) (s.sales.sale id) s.ledger allow actor seed q).attach
      return ⟨_,_,.deposit ok.1 ok.2 run⟩
    else none
  | .pay key refund => do
    let ⟨u,found⟩ ← (s.tickets key).attach
    let id := u.original.sale
    if ok : c.collecting = false ∧ id ∈ s.names ∧ Located c s key u ∧ Window c id ∧
        c.tick id ∣ u.original.bought then
      let ⟨(_,_,_),run⟩ ← (payout (c.factory.terms id) (s.sales.sale id) s.ledger allow actor now
        (c.tick id) (request c s key u refund)).attach
      return ⟨_,_,.pay ok.1 found ok.2.1 ok.2.2.1 ok.2.2.2.1 ok.2.2.2.2 run⟩
    else none
  | .withdraw id => do
    if ok : c.collecting = false ∧ id ∈ s.names ∧ Window c id then
      let ⟨(_,_,_),run⟩ ← (payout (c.factory.terms id) (s.sales.sale id) s.ledger allow actor now
        (c.tick id) .withdraw).attach
      return ⟨_,_,.withdraw ok.1 ok.2.1 ok.2.2 run⟩
    else none

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let action ← read c d.resolve a.ticket r
  let plan ← prepare c s actor (c.now a.ticket) action
  if a.ticket.address = c.address ∧ c.assetOps a.ticket = true ∧ s.slot ≤ c.now a.ticket ∧
      b.ops = plan.ops then return plan.out
  else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes) (ρ : Resolution n)
    (c : Manager n) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

structure Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (v : State n) (a : Approval n) (r : Route) (actor : Fin n) (i : Action) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.address
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  granted : c.assetOps a.ticket = true
  fields : Fields c d.resolve a.ticket r i
  time : s.slot ≤ c.now a.ticket
  effect : Effect c s actor (c.now a.ticket) i v x.inv.ops

theorem applied (ok : step d c s (batch x) = some v) :
    ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨action,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨plan,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guards
    obtain ⟨addr,role,time,ops⟩ := guards
    cases rest
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    have hit := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
    change x.inv.ops = plan.ops at ops
    exact ⟨a,r,actor,action,lookup_iff.mp look,name,signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,
      fields input,time,by rw [ops]; exact plan.effect⟩
  · contradiction

structure Ready (c : Manager n) (s : State n) : Prop where
  backed : Ledger.Backed c.origin
  pool : Pool c.factory c.origin s.ledger s.names s.sales
  collection : c.collecting = true →
    SalePair.Projection.History c.executor c.factory c.origin s.ledger s.names s.sales s.cache
  allocations : ∃ j, SaleTickets.History c.factory c.executor s.tickets j

variable {ops : List (Ledger.Op n)}

private theorem paid_leg {terms : SaleIssuance.Terms n} {u t : Launchpad.Sale} {tick : Nat}
    {req : Request n} {before after : Ledger.State n}
    (ok : payout terms u before allow actor now tick req = some (after,t,q)) :
    Ledger.run allow before
      (leg (SalePayout.Projection.asset terms req) terms.factory actor q) = some after := by
  unfold payout at ok
  split at ok
  · obtain ⟨⟨_,_⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [leg,Ledger.run,paid]; rfl
  · contradiction

theorem Effect.ledger (effect : Effect c s actor now i v ops) (init : Ready c s) :
    Ledger.run allow s.ledger ops = some v.ledger := by
  cases effect with
  | create _ _ _ _ ok => exact (SaleIssuance.accepted ok).2.1
  | buy mode _ _ ok =>
    have paid := ((SalePair.payment_iff (init.collection mode).coherent).mp ok).2.2
    unfold SaleIssuance.Projection.contribute at paid
    dsimp only at paid
    split at paid
    · obtain ⟨_,sent,rfl⟩ := Option.map_eq_some_iff.mp paid
      rw [leg,Ledger.run]
      erw [sent]; rfl
    · contradiction
  | deposit _ _ ok =>
    unfold SaleInventory.Projection.deposit at ok
    split at ok
    · obtain ⟨_,sent,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      rw [leg,Ledger.run,sent]; rfl
    · contradiction
  | pay _ _ _ _ _ _ ok => exact paid_leg ok
  | withdraw _ _ _ ok => exact paid_leg ok

theorem Effect.preserved (effect : Effect c s actor now i v ops) (init : Ready c s) :
    Ready c v := by
  obtain ⟨journal,proof⟩ := init.allocations
  cases effect with
  | @create id u mode _ factory _ ok =>
    have trace : SalePair.Projection.History c.executor c.factory c.origin u.ledger
        (id :: s.names) (addSale s.sales id u.sale) s.cache := .create (init.collection mode) factory ok
    exact ⟨init.backed,SalePayout.start (trace.safe init.backed),fun _ => trace,journal,proof⟩
  | @buy id key q u pair mode known _ ok =>
    have old := init.collection mode
    have trace : SalePair.Projection.History c.executor c.factory c.origin u.ledger
        s.names (record s.sales id u.sale) (some pair) := .pay old known ok
    exact ⟨init.backed,SalePayout.start (trace.safe init.backed),fun _ => trace,journal,
      .buy proof old.coherent ok⟩
  | deposit mode known ok =>
    exact ⟨init.backed,SaleInventory.funding init.pool known ok,by simp [mode],journal,proof⟩
  | @pay key q refund u l sale mode found known located window aligned ok =>
    have scale : SalePayout.aligned (c.tick u.original.sale) (request c s key u refund) := by
      cases refund
      · exact aligned
      · trivial
    have released := SalePayout.settle init.pool known (located.slot refund) window.1 window.2 scale ok
    have hist := SaleTickets.History.pay (refund := refund) (left := leftOf s u (c.index key))
      (right := rightOf s u (c.index key)) proof found (init.pool.rows _ known).2
      (located.slot refund) window.1 window.2 scale ok
    exact ⟨init.backed,released.1,by simp [mode],_,hist⟩
  | withdraw mode known window ok =>
    have release := SalePayout.settle init.pool known (r := .withdraw) trivial
      window.1 window.2 trivial ok
    exact ⟨init.backed,release.1,by simp [mode],journal,proof⟩

structure Retained (s z : State n) : Prop where
  time : s.slot ≤ z.slot
  sales : ∀ id ∈ s.names, id ∈ z.names
  tickets : ∀ key u, s.tickets key = some u →
    ∃ w, z.tickets key = some w ∧ w.original = u.original ∧ u.claimed ≤ w.claimed ∧
      (u.refunded = true → w.refunded = true)

theorem Retained.refl (s : State n) : Retained s s :=
  ⟨Nat.le_refl _,fun _ mem => mem,fun _ u h => ⟨u,h,rfl,Nat.le_refl _,fun k => k⟩⟩

theorem Retained.trans (one : Retained s v) (two : Retained v z) : Retained s z := by
  refine ⟨Nat.le_trans one.time two.time,fun id h => two.sales id (one.sales id h),?_⟩
  intro k u h
  obtain ⟨b,mid,t,le,flag⟩ := one.tickets k u h
  obtain ⟨a,after,r,le',flag'⟩ := two.tickets k b mid
  exact ⟨a,after,r.trans t,Nat.le_trans le le',flag' ∘ flag⟩

theorem Effect.retained (effect : Effect c s actor now i v ops) (init : Ready c s)
    (time : s.slot ≤ now) : Retained s v := by
  cases effect with
  | create =>
    exact ⟨time,fun _ h => List.mem_cons_of_mem _ h,(Retained.refl s).tickets⟩
  | deposit | withdraw =>
    exact ⟨time,(Retained.refl s).sales,(Retained.refl s).tickets⟩
  | @buy id key q u p mode known pos ok =>
    refine ⟨time,(Retained.refl s).sales,?_⟩
    intro k old found
    have ne : k ≠ key := by
      rintro rfl
      have purchaseOk := ((SalePair.payment_iff (init.collection mode).coherent).mp ok).2.2
      have fresh := (SaleIssuance.paid_allocation purchaseOk).2.1
      rw [found] at fresh
      contradiction
    exact ⟨old,by simp [bought,put,ne,found],rfl,Nat.le_refl _,fun h => h⟩
  | @pay key q refund u l sale mode found known located window aligned ok =>
    refine ⟨time,(Retained.refl s).sales,?_⟩
    intro k old hit
    by_cases same : k = key
    · subst k
      have eq := Option.some.inj (found.symm.trans hit)
      subst old
      refine ⟨advance u refund q,by simp [released,put],?_⟩
      cases refund <;> simp [advance]
    · exact ⟨old,by simp [released,put,same,hit],rfl,Nat.le_refl _,fun h => h⟩
variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

structure At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop where
  ready : Ready c s
  retained : Retained start s
  ledger : s.ledger = l

theorem advanceAt (d : Policy n) (c : Manager n) (start s z : State n)
    (x : MultiSigner.Call n) (l u : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some u)
    (ok : step d c s (batch x) = some z) : At c start z u := by
  obtain ⟨initial,kept,rfl⟩ := prior
  obtain ⟨_,_,_,_,app⟩ := applied ok
  exact ⟨app.effect.preserved initial,kept.trans (app.effect.retained initial app.time),
    SwapPosted.same_run (app.effect.ledger initial) ran⟩

structure Checked (d : Policy n) (c : Manager n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At c start z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c start v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v a route actor i, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c start u (ledger start.ledger l) ∧ At c start v t ∧
      Applied d c u x v a route actor i ∧ Retained v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advanceAt d c start)
      ⟨initial,.refl _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advanceAt d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advanceAt d c v)
      ⟨after.ready,.refl _,after.ledger⟩ last
    obtain ⟨a,route,actor,i,app⟩ := applied one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.retained⟩

theorem At.accounting {l : Ledger.State n} (atState : At c start s l) :
    Ledger.Backed l ∧
    (∀ a, l.balance a c.factory.account =
      c.origin.balance a c.factory.account + (s.names.map (SalePayout.dueFor c.factory s.sales a)).sum) ∧
    ∃ journal, SaleTickets.History c.factory c.executor s.tickets journal ∧
      ∀ k u, s.tickets k = some u →
        SaleTickets.Sound c.factory u (journal k) ∧
        ((SaleTickets.total false (journal k) ≤ u.original.bought ∧ SaleTickets.total true (journal k) = 0) ∨
         (SaleTickets.total false (journal k) = 0 ∧ SaleTickets.total true (journal k) = u.original.paid)) := by
  rw [← atState.ledger]
  obtain ⟨j,h⟩ := atState.ready.allocations
  exact ⟨atState.ready.pool.backed,atState.ready.pool.balance,j,h,
    fun _ _ found => ⟨SaleTickets.rights h found,SaleTickets.exclusive h found⟩⟩

theorem Effect.issuance (call : Effect c s actor now (.create id) v ops) (init : Ready c s) :
    let a := c.factory.terms id
    actor = c.owner ∧ actor = a.owner ∧ id ∉ s.names ∧ id ∈ v.names ∧
    ops = issue a ∧ v.ledger.supply a.token = a.supply ∧
    v.ledger.balance a.token c.factory.account = a.claims + a.seed ∧
    v.ledger.balance a.token a.treasury = a.supply - a.claims - a.seed ∧
    v.ledger.policy a.token = .closed := by
  cases call with
  | @create _ u mode owner vault _ ok =>
    obtain ⟨who,fresh,_,supply,held,residual,closed⟩ := SaleIssuance.issuance ok init.pool.backed
    obtain ⟨_,_,sale,total⟩ := SaleIssuance.accepted ok
    rw [sale,vault] at held
    exact ⟨owner,who,of_decide_eq_true fresh,List.mem_cons_self,rfl,supply.trans total,held,residual,closed⟩

theorem Effect.no_reissue (call : Effect c s actor now (.create id) v ops) (init : Ready c s)
    (later : Retained v z) {who : Fin n} {h : Nat} {w : State n} {ys : List (Ledger.Op n)} :
    ¬ Effect c z who h (.create id) w ys := by
  intro again
  have known := later.sales _ (call.issuance init).2.2.2.1
  cases again with
  | create _ _ _ _ ok =>
    have guards := (SaleIssuance.accepted ok).1
    simp [SaleIssuance.Projection.approved,status,known] at guards

theorem Effect.purchased (call : Effect c s actor now (.buy id key q) v ops) (init : Ready c s) :
    let t := c.factory.terms id
    let allocation := SaleTickets.Projection.issue t id actor q
    s.tickets key = none ∧ v.tickets key = some allocation ∧
    Located c v key allocation ∧ v.cache = some c.executor.pair ∧
    0 < allocation.original.bought ∧
    v.ledger.balance t.payment actor + q = s.ledger.balance t.payment actor ∧
    v.ledger.balance t.payment c.factory.account = s.ledger.balance t.payment c.factory.account + q := by
  cases call with
  | @buy _ _ _ u p mode known position ok =>
    obtain ⟨pair,_,contribution⟩ := (SalePair.payment_iff (init.collection mode).coherent).mp ok
    obtain ⟨_,fresh,_,_,_,_,positive,debit,credit,book,_⟩ := SaleIssuance.paid_allocation contribution
    rw [(init.pool.rows _ known).1] at credit
    refine ⟨Option.isNone_iff_eq_none.mp fresh,by simp [bought,put],?_,congrArg some pair,
      positive,debit,credit⟩
    refine ⟨position.2,?_⟩
    change u.sale.book = _ at book
    simp [rightOf,leftOf,bought,SaleTickets.Projection.issue,record,book,row,position.1,item]

theorem Effect.inventory {seed : Bool}
    (call : Effect c s actor now (.deposit id seed q) v ops) (init : Ready c s) :
    let t := c.factory.terms id
    actor = t.owner ∧ 0 < q ∧ v.ledger.balance t.token actor + q = s.ledger.balance t.token actor ∧
    v.ledger.balance t.token c.factory.account = s.ledger.balance t.token c.factory.account + q ∧
    ∀ a, v.ledger.supply a = s.ledger.supply a := by
  cases call with
  | deposit _ known ok =>
    obtain ⟨vault,safe⟩ := init.pool.rows _ known
    obtain ⟨owner,_,pos,_,_,debit,_,sup,amount⟩ := SaleInventory.received safe ok
    have held := (amount (c.factory.terms id).token).1
    rw [vault,ite_eq_left rfl] at held
    exact ⟨owner,pos,debit,held,sup⟩

theorem Effect.no_rebuy (call : Effect c s actor now (.buy id key q) v ops) (init : Ready c s)
    (later : Retained v z) {who : Fin n} {h amount j : Nat} {w : State n} {ys : List (Ledger.Op n)}
    (next : Ready c z) : ¬ Effect c z who h (.buy j key amount) w ys := by
  intro again
  obtain ⟨_,present,_⟩ := later.tickets key _ (call.purchased init).2.1
  rw [(again.purchased next).1] at present
  contradiction

theorem Effect.payment {refund : Bool} (call : Effect c s actor now (.pay key refund) v ops)
    (init : Ready c s) :
    ∃ u q, s.tickets key = some u ∧ v.tickets key = some (advance u refund q) ∧
      actor = u.original.buyer ∧
      let j := u.original.sale
      let req := request c s key u refund
      SalePayout.Paid (c.factory.terms j) (s.sales.sale j) (v.sales.sale j) s.ledger v.ledger actor req q ∧
      ∀ auth who, payout (c.factory.terms j) (v.sales.sale j) v.ledger auth who now (c.tick j)
        (SalePayout.reread q req) = none := by
  cases call with
  | @pay _ q _ u l sale mode found known located window aligned ok =>
    have scale : SalePayout.aligned (c.tick u.original.sale) (request c s key u refund) := by
      cases refund
      · exact aligned
      · trivial
    have paid := SalePayout.paid (init.pool.rows _ known).2 (located.slot refund) window.1 window.2 scale ok
    refine ⟨u,q,found,by simp [released,put],by cases refund <;> exact paid.authorized,?_⟩
    simp only [released,written,record,ite_true]
    exact ⟨paid,fun auth who => (SalePayout.no_replay ok auth who).2⟩

theorem Effect.after_refund (call : Effect c s actor now (.pay key true) v ops) (init : Ready c s)
    (later : Retained v z) {who : Fin n} {h : Nat} {w : State n} {ys : List (Ledger.Op n)}
    {refund : Bool} : ¬ Effect c z who h (.pay key refund) w ys := by
  obtain ⟨u,_,prior,seen,_⟩ := call.payment init
  obtain ⟨a,hit,same,_,flag⟩ := later.tickets key _ seen
  obtain ⟨_,history⟩ := init.allocations
  have positive := (SaleTickets.rights history prior).issued.positive
  have amount : a.original.paid ≠ 0 := by rw [same]; exact Nat.ne_of_gt positive
  have finished := flag rfl
  intro again
  cases again with
  | @pay _ _ _ b _ _ _ found _ _ _ _ ok =>
    have eq : b = a := Option.some.inj (found.symm.trans hit)
    subst b
    unfold payout at ok
    split at ok
    · cases refund <;> simp [request,select,SalePayout.Projection.amount,finished,amount] at ok
    · contradiction

theorem Effect.withdrawal (call : Effect c s actor now (.withdraw id) v ops) (init : Ready c s) :
    ∃ q, actor = (c.factory.terms id).owner ∧
      SalePayout.Paid (c.factory.terms id) (s.sales.sale id) (v.sales.sale id)
        s.ledger v.ledger actor .withdraw q ∧
      ∀ auth who, payout (c.factory.terms id) (v.sales.sale id) v.ledger auth who now (c.tick id)
        .withdraw = none := by
  cases call with
  | @withdraw j q _ _ _ known window ok =>
    have paid := SalePayout.paid (r := .withdraw) (init.pool.rows _ known).2 trivial
      window.1 window.2 trivial ok
    simp only [written,record,ite_true]
    exact ⟨q,paid.authorized,paid,fun auth who => (SalePayout.no_replay ok auth who).2⟩

end SoraSwap.SalePosted
