/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.SaleInventory

/-!
A single factory or executor address, pinned nested targets, one reserved
DLMM position and fixed bin parameters. The host supplies the complete
sale index, authentic configuration, role checks, block heights, physical
position binding, representable quantities and atomic nested execution.
The direct executor may spend only the separately identified free budget.
-/
namespace SoraSwap.SeedPosted
open AssetIntent (Ticket)
open AssetPermit (Approval)
open AssetInstruction (Resolution)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open MultiSigner (Step ledger)
open SaleLifecycle.Projection (Book request closeAt finish)
open SaleCustody.Projection (Factory config record)
open SaleInventory.Projection (prepare addClaims finalize)
open SaleActivation.Projection (permit seeded proceeds activate)
open SalePayout (Pool allocated dueFor)
open Liquidity (Side Request Terms)
open Liquidity.Projection (accept deposit pair)
open AuctionSettlement.Projection (leg)

inductive Mode where
  | factory | executor
  deriving DecidableEq

structure Manager (n : Nat) where
  address : String
  mode : Mode
  factory : Factory n
  names : List Nat
  identify : String → Option Nat
  name : Nat → String
  inverse : ∀ raw id, identify raw = some id → name id = raw
  plans : Nat → Option (Nat × Nat)
  now : Ticket → Nat
  assetOps : Ticket → Bool
  executor : Fin n
  vault : Fin n
  base : Ledger.Asset
  quote : Ledger.Asset
  distinct : base ≠ quote
  first : factory.account ≠ executor
  second : executor ≠ vault
  isolated : factory.account ≠ vault
  paused : Bool
  allowedFactory : Fin n
  allowedExecutor : Fin n
  positionOwner : Fin n
  positionBin : Int
  initial : Int
  active : Int
  price : Nat
  pips : Nat
  baseTick : Nat
  quoteTick : Nat
  cap : Nat
  positive : 0 < price
  tb : 0 < baseTick
  tq : 0 < quoteTick
  fee : pips < 1000000
  protectedFunds : Ledger.Asset → Nat
  otherBase : Nat
  otherQuote : Nat

structure Counters where
  count : Nat
  base : Nat
  quote : Nat
  shares : Nat

structure Receipt where
  payment : Nat
  tokens : Nat
  shares : Nat
  treasury : Nat

structure State (n : Nat) where
  ledger : Ledger.State n
  slot : Nat
  sales : Book
  receipts : Nat → Option Receipt
  totals : Counters
  free : Ledger.Asset → Nat
  base : Side
  quote : Side

variable {n : Nat}

def buffer (c : Manager n) (free : Ledger.Asset → Nat) : Ledger.State n :=
  ⟨fun _ => .absent,fun _ => 0,fun a _ => c.protectedFunds a + free a⟩

structure Ready (c : Manager n) (s : State n) : Prop where
  pool : Pool c.factory (buffer c s.free) s.ledger c.names s.sales
  indexed : SaleLifecycle.Indexed (config c.factory) c.names s.sales
  bin : Liquidity.Backed s.base s.quote s.ledger c.vault c.base c.quote c.otherBase c.otherQuote

inductive Route where
  | executor | finalize | seed
  deriving DecidableEq

def Route.name : Route → String
  | .executor => "launchpad.liquidity_executor.seed_liquidity"
  | .finalize => "launchpad.sale_factory.finalize_sale_activation"
  | .seed => "launchpad.sale_factory.seed_liquidity"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name,match r with
    | .executor => [⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩]
    | .finalize => [⟨"sale",.name⟩,⟨"claim_inventory_amount",.quantity⟩]
    | .seed => [⟨"sale",.name⟩]⟩

def routes : List Route := [.executor,.finalize,.seed]
def route (name : String) := routes.find? fun r => decide (r.name = name)
def Route.mode : Route → Mode
  | .executor => .executor
  | _ => .factory

def allowed (c : Manager n) (name : String) := (route name).any (fun r => r.mode == c.mode)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "launchpad." &&
      (s.root.endsWith ".seed_liquidity" || s.root.endsWith ".finalize_sale_activation")) =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Action where
  | direct (base quote : Nat)
  | sale (id : Nat) (claim : Option Nat)

def identify (c : Manager n) (t : Ticket) := (t.args.lookup "sale").bind c.identify
def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity

def read (c : Manager n) (t : Ticket) : Route → Option Action
  | .executor => do return .direct (← quantity t "amount_in") (← quantity t "min_out")
  | .finalize => do return .sale (← identify c t) (some (← quantity t "claim_inventory_amount"))
  | .seed => do return .sale (← identify c t) none

def Fields (c : Manager n) (t : Ticket) : Route → Action → Prop
  | .executor,.direct x y => t.args.lookup "amount_in" = some (AssetNumber.magnitude x) ∧
    t.args.lookup "min_out" = some (AssetNumber.magnitude y)
  | .finalize,.sale id (some q) => t.args.lookup "sale" = some (c.name id) ∧
    c.identify (c.name id) = some id ∧ t.args.lookup "claim_inventory_amount" = some (AssetNumber.magnitude q)
  | .seed,.sale id none => t.args.lookup "sale" = some (c.name id) ∧ c.identify (c.name id) = some id
  | _,_ => False

variable {d : Policy n} {c : Manager n} {s v start z : State n} {x : MultiSigner.Call n}
  {t : Ticket} {r : Route} {i : Action} {actor : Fin n} {a : Approval n}
  {id q now u w : Nat} {claim : Option Nat} {b k : Book} {auth : Ledger.Admit n}
  {l out : Ledger.State n} {m : Terms}

private theorem qty {field : String} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

theorem identified (ok : identify c t = some id) :
    t.args.lookup "sale" = some (c.name id) ∧ c.identify (c.name id) = some id := by
  obtain ⟨_,arg,key⟩ := Option.bind_eq_some_iff.mp ok
  rw [c.inverse _ _ key]
  exact ⟨arg,key⟩

theorem fields (ok : read c t r = some i) : Fields c t r i := by
  cases r <;> obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp ok
  case seed => cases rest; exact identified one
  all_goals obtain ⟨_,two,eq⟩ := Option.bind_eq_some_iff.mp rest; cases eq
  · exact ⟨qty one,qty two⟩
  · exact ⟨(identified one).1,(identified one).2,qty two⟩

def order (c : Manager n) (x y : Nat) : Request :=
  ⟨x,y,c.baseTick,c.quoteTick,c.price,c.pips,c.cap,0,c.initial,c.active⟩

def path (c : Manager n) (actor : Fin n) (now : Nat) : SaleActivation.Projection.Route n :=
  ⟨actor,c.executor,c.allowedFactory,c.allowedExecutor,c.vault,c.base,c.quote,c.initial,now,true,c.paused⟩

def enabled (c : Manager n) :=
  c.paused = false ∧ c.allowedFactory = c.factory.account ∧ c.allowedExecutor = c.executor ∧
    c.positionOwner = c.executor ∧ c.positionBin = c.initial

instance (c : Manager n) : Decidable (enabled c) := by unfold enabled; infer_instance

def stage (c : Manager n) (s : State n) (id : Nat) (actor : Fin n) (now : Nat) : Option Nat → Option Book
  | none => some s.sales
  | some _ => prepare c.factory s.sales id actor now

def extra (b : Book) (id q : Nat) :=
  if q > 0 then record b id {(b.sale id) with inventory := (b.sale id).inventory + q} else b

def refill (c : Manager n) (id : Nat) (actor : Fin n) (q : Nat) :=
  leg actor c.factory.account (c.factory.terms id).token q

def stagePair (c : Manager n) (x y : Nat) :=
  pair c.factory.account c.executor c.base c.quote x y

def depositPair (c : Manager n) (x y : Nat) :=
  pair c.executor c.vault c.base c.quote x y

def journal (c : Manager n) (id : Nat) (actor : Fin n) (q : Nat) (s : Launchpad.Sale) (r : Request) :=
  refill c id actor q ++ (stagePair c r.base r.quote ++ (depositPair c r.base r.quote ++
    leg c.factory.account (c.factory.terms id).treasury (c.factory.terms id).payment (proceeds s r)))

def spend (c : Manager n) (s : State n) (x y : Nat) (a : Ledger.Asset) :=
  s.free a - ((if a = c.base then x else 0) + (if a = c.quote then y else 0))

def counters (s : State n) (r : Request) (m : Terms) : Counters :=
  ⟨s.totals.count + 1,s.totals.base + r.base,s.totals.quote + r.quote,s.totals.shares + m.minted⟩

def update (s : State n) (now : Nat) (r : Request) (m : Terms) (sales : Book)
    (receipts : Nat → Option Receipt) (free : Ledger.Asset → Nat) (out : Ledger.State n) : State n :=
  ⟨out,now,sales,receipts,counters s r m,free,
    deposit s.base r.base m.fb m.minted,deposit s.quote r.quote m.fq m.minted⟩

def activation (s : State n) (now id : Nat) (sales : Book) (r : Request) (m : Terms) :=
  let receipt : Receipt := ⟨r.base,r.quote,m.minted,proceeds (sales.sale id) r⟩
  update s now r m (record sales id (seeded (sales.sale id) r))
    (fun k => if k = id then some receipt else s.receipts k) s.free

def standalone (c : Manager n) (s : State n) (now u w : Nat) (m : Terms) :=
  update s now (order c u w) m s.sales s.receipts (spend c s u w)

def owner (c : Manager n) (s : State n) (actor : Fin n) (id : Nat) :=
  id ∈ c.names ∧ (c.factory.terms id).factory = c.factory.account ∧
    actor = (c.factory.terms id).owner ∧ actor ≠ c.factory.account ∧ actor ≠ c.vault ∧
    actor ≠ c.executor ∧ (c.factory.terms id).treasury ≠ c.factory.account ∧
    (c.factory.terms id).treasury ≠ c.vault ∧ (c.factory.terms id).treasury ≠ c.executor ∧
    (s.sales.sale id).phase ≠ .seeded ∧ (s.receipts id).isNone

instance (c : Manager n) (s : State n) (actor : Fin n) (id : Nat) :
    Decidable (owner c s actor id) := by unfold owner; infer_instance

inductive Transition (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) :
    Action → (Ledger.State n → State n) × List (Ledger.Op n) → Prop
  | direct {u w : Nat} {m : Terms}
      (who : actor = c.factory.account) (budget : u ≤ s.free c.base ∧ w ≤ s.free c.quote)
      (route : Liquidity.Projection.route true true c.executor c.allowedExecutor c.initial (order c u w))
      (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m) :
      Transition c s actor now (.direct u w)
        (standalone c s now u w m,stagePair c u w ++ depositPair c u w)
  | sale {id : Nat} {claim : Option Nat} {u w : Nat} {b : Book} {m : Terms}
      (who : owner c s actor id) (pair : c.plans id = some (u,w))
      (before : stage c s id actor now claim = some b)
      (permitted : permit (c.factory.terms id) ((extra b id (claim.getD 0)).sale id)
        (path c actor now) (order c u w))
      (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m) :
      Transition c s actor now (.sale id claim)
        (activation s now id (extra b id (claim.getD 0)) (order c u w) m,
         journal c id actor (claim.getD 0) ((extra b id (claim.getD 0)).sale id) (order c u w))

def plan (c : Manager n) (s : State n) (actor : Fin n) (now : Nat) (i : Action) :
    Option {p // Transition c s actor now i p} :=
  match i with
  | .direct u w =>
    if ready : actor = c.factory.account ∧ (u ≤ s.free c.base ∧ w ≤ s.free c.quote) ∧
        Liquidity.Projection.route true true c.executor c.allowedExecutor c.initial (order c u w) then
      (accept (order c u w) s.base.reserve s.quote.reserve s.base.total).attach.bind
        fun terms => some ⟨_,.direct ready.1 ready.2.1 ready.2.2 terms.property⟩
    else none
  | .sale id claim =>
    if who : owner c s actor id then do
      let payment ← (c.plans id).attach
      let before ← (stage c s id actor now claim).attach
      let r := order c payment.val.1 payment.val.2
      if ok : permit (c.factory.terms id) ((extra before.val id (claim.getD 0)).sale id)
          (path c actor now) r then
        (accept r s.base.reserve s.quote.reserve s.base.total).attach.bind
          fun terms => some ⟨_,.sale who payment.property before.property ok terms.property⟩
      else none
    else none

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  let a ← lookup d b
  let r ← route b.name
  let actor ← d.resolve.account (d.users a.ticket.key).account
  let i ← read c a.ticket r
  let choice ← plan c s actor (c.now a.ticket) i
  if a.ticket.address = c.address ∧ r.mode = c.mode ∧ c.assetOps a.ticket = true ∧
      enabled c ∧ s.slot ≤ c.now a.ticket ∧ b.ops = choice.val.2 ∧ b.ops ≠ [] then
    return choice.val.1 (← Ledger.run (fun _ _ => true) s.ledger b.ops)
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
  mode : r.mode = c.mode
  binding : enabled c
  fields : Fields c a.ticket r i
  clock : s.slot ≤ v.slot ∧ v.slot = c.now a.ticket
  chosen : ∃ next, Transition c s actor v.slot i (next,x.inv.ops) ∧ v = next v.ledger
  nonempty : x.inv.ops ≠ []
  actual : Ledger.run x.inv.auth s.ledger x.inv.ops = some v.ledger

theorem applied (ran : Ledger.run x.inv.auth s.ledger x.inv.ops = some out)
    (ok : step d c s (batch x) = some v) :
    v.ledger = out ∧ ∃ a r actor i, Applied d c s x v a r actor i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guard
    obtain ⟨addr,mode,role,bound,clock,ops,active⟩ := guard
    obtain ⟨l,paid,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    have same : l = out := SwapPosted.same_run paid ran
    obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
    unfold route at path
    have chosen := List.find?_some path
    have name : (batch x).name = r.name := (of_decide_eq_true chosen).symm
    have state : (choice.val.1 l).ledger = l ∧ (choice.val.1 l).slot = c.now a.ticket := by
      obtain ⟨⟨next,lines⟩,good⟩ := choice
      cases good <;> exact ⟨rfl,rfl⟩
    refine ⟨state.1.trans same,a,r,actor,i,lookup_iff.mp look,name,
      signature issued.valid.declared (root.trans name),
      by rw [issued.valid.address,addr],by rw [issued.valid.authority]; exact who,role,mode,bound,
      fields input,⟨by rw [state.2]; exact clock,state.2⟩,⟨choice.val.1,?_,by rw [state.1]⟩,
      active,by rw [state.1,same]; exact ran⟩
    change Transition c s actor _ i (choice.val.1,(batch x).ops)
    rw [ops,state.2]
    exact choice.property
  · contradiction

private theorem separate {xs ys : List (Ledger.Op n)}
    (ran : Ledger.run auth l (xs ++ ys) = some out) :
    ∃ mid, Ledger.run auth l xs = some mid ∧ Ledger.run auth mid ys = some out := by
  induction xs generalizing l with
  | nil => exact ⟨l,rfl,ran⟩
  | cons op xs ih =>
    obtain ⟨post,h,next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨mid,pre,pay⟩ := ih next
    exact ⟨mid,by rw [Ledger.run,h]; exact pre,pay⟩

theorem staged (initial : Ready c s)
    (before : stage c s id actor now claim = some b) :
    SaleLifecycle.Indexed (config c.factory) c.names b ∧
    Pool c.factory (buffer c s.free) s.ledger c.names b ∧
    (∀ k, k ≠ id → b.sale k = s.sales.sale k) ∧
    (b.sale id).raised = (s.sales.sale id).raised ∧
    (b.sale id).seed = (s.sales.sale id).seed ∧
    (b.sale id).inventory = (s.sales.sale id).inventory := by
  cases claim with
  | none =>
    cases before
    exact ⟨initial.indexed,initial.pool,fun _ _ => rfl,rfl,rfl,rfl⟩
  | some q =>
    simp only [stage,prepare] at before
    split at before
    · split at before
      · rename_i phase
        have idx := SaleLifecycle.indexed_request initial.indexed actor.val true before
        simp only [request,ite_true] at before
        split at before
        · rename_i guard
          have eq := (initial.indexed.sound.dense.reverse id guard.1).2
          cases before
          refine ⟨idx,⟨initial.pool.unique,initial.pool.backed,
            fun j hj => ⟨(initial.pool.rows j hj).1,idx.sound.backing j⟩,?_⟩,
            fun j ne => by simp [closeAt,eq,ne],?_,?_,?_⟩
          · intro coin
            rw [initial.pool.balance]
            congr 2
            apply List.map_congr_left
            intro k _
            by_cases same : k = id
            · subst k
              simp only [dueFor,allocated,closeAt,eq,ite_true,finish,Launchpad.stock,Launchpad.cash,phase]
              by_cases soft : (config c.factory).soft id ≤ (s.sales.sale id).raised <;> simp [soft]
            · simp [dueFor,closeAt,eq,same]
          all_goals simp [closeAt,eq,finish]
        · contradiction
      · cases before
        exact ⟨initial.indexed,initial.pool,fun _ _ => rfl,rfl,rfl,rfl⟩
    · contradiction

theorem topped (who : owner c s actor id)
    (funded : Ledger.run auth s.ledger (refill c id actor q) = some l) :
    addClaims c.factory s.ledger b id auth actor q = some (l,extra b id q) ∧
    l.supply = s.ledger.supply ∧
    ∀ a, l.balance a c.vault = s.ledger.balance a c.vault ∧
      l.balance a c.executor = s.ledger.balance a c.executor := by
  obtain ⟨_,factory,caller,apart,pool,exec,_⟩ := who
  by_cases positive : q > 0
  · simp only [refill,leg,positive,ite_true,Ledger.run] at funded
    obtain ⟨post,paid,eq⟩ := Option.bind_eq_some_iff.mp funded
    cases eq
    obtain ⟨_,delta,supply⟩ := Ledger.exact_step paid
    refine ⟨?_,?_,?_⟩
    · simp [addClaims,positive,SaleInventory.Projection.deposit,factory,
        ← caller,apart,paid,extra]
    · funext coin
      by_cases same : coin = (c.factory.terms id).token
      · simpa [same,Ledger.issued,Ledger.destroyed] using supply
      · exact (Ledger.frame paid coin same).2.1
    · intro coin
      by_cases same : coin = (c.factory.terms id).token
      · subst coin
        exact ⟨by simpa [Ledger.debit,Ledger.credit,pool.symm,c.isolated.symm] using (delta c.vault).2,
          by simpa [Ledger.debit,Ledger.credit,exec.symm,c.first.symm] using (delta c.executor).2⟩
      · rw [(Ledger.frame paid coin same).2.2]; exact ⟨rfl,rfl⟩
  · simp only [refill,leg,positive,ite_false,Ledger.run,Option.some.injEq] at funded
    subst l
    exact ⟨by simp [addClaims,extra,positive],rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem market (c : Manager n) (u w : Nat) : Liquidity.Market (order c u w) :=
  ⟨c.positive,c.tb,c.tq,c.fee⟩

theorem bound (who : owner c s actor id) (now : Nat) :
    SaleActivation.Bound (c.factory.terms id) (path c actor now) := by
  obtain ⟨_,factory,_,_,_,_,toTreasury,_⟩ := who
  refine ⟨c.distinct,by rw [factory]; exact c.first,c.second,by rw [factory]; exact c.isolated,
    by rw [factory]; exact toTreasury.symm⟩

theorem completed (who : owner c s actor id)
    (permitted : permit (c.factory.terms id) ((extra b id q).sale id)
      (path c actor now) (order c u w))
    (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m)
    (ran : Ledger.run auth s.ledger
      (journal c id actor q ((extra b id q).sale id) (order c u w)) = some out) :
    ∃ l z, Ledger.run auth s.ledger (refill c id actor q) = some l ∧
      activate (c.factory.terms id) ((extra b id q).sale id) (path c actor now)
        (order c u w) s.base s.quote l auth auth auth = some z ∧
      z.ledger = out ∧ z.terms = m := by
  obtain ⟨l,first,rest⟩ := separate ran
  obtain ⟨mid,second,rest⟩ := separate rest
  obtain ⟨last,third,pay⟩ := separate rest
  have positive := (Liquidity.admission accepted).positive
  refine ⟨l,⟨mid,last,out,m⟩,first,?_,rfl,rfl⟩
  rw [activate,ite_eq_left permitted]
  simp only [bind,accepted,path,who.2.1,Option.bind_some,ite_eq_left positive]
  change Ledger.run auth l (stagePair c u w) = some mid at second
  change Ledger.run auth mid (depositPair c u w) = some last at third
  unfold stagePair at second
  unfold depositPair at third
  simp only [order] at pay ⊢
  simp only [second,third,Option.bind_some,pay]

theorem retainedIndex {f : Factory n} {names : List Nat} {y : Launchpad.Sale}
    (initial : SaleLifecycle.Indexed (config f) names b)
    (inactive : (b.sale id).phase ≠ .collecting) (phase : y.phase = .seeded)
    (valid : Launchpad.Valid (f.terms id).hard y) :
    SaleLifecycle.Indexed (config f) names (record b id y) := by
  have same (j : Nat) : ((record b id y).sale j).phase = .collecting ↔
      (b.sale j).phase = .collecting := by
    by_cases eq : j = id <;> simp [record,eq,phase,inactive]
  refine ⟨⟨initial.sound.dense,fun j live => (same j).mpr (initial.sound.active j live),?_⟩,
    initial.limit,fun j => by rw [same]; exact initial.lookup j⟩
  intro j
  by_cases eq : j = id
  · simpa [record,eq,config] using valid
  · simpa [record,eq] using initial.sound.backing j

theorem extra_eq (b : Book) (id q : Nat) :
    (extra b id q).sale id = {(b.sale id) with inventory := (b.sale id).inventory + q} := by
  by_cases pos : 0 < q
  · simp [extra,pos,record]
  · simp [extra,Nat.eq_zero_of_not_pos pos]

theorem extra_record (b : Book) (id q : Nat) (row : Launchpad.Sale) :
    record (extra b id q) id row = record b id row := by
  unfold extra
  split
  · simp only [record]
    congr 1
    funext j
    by_cases eq : j = id <;> simp [eq]
  · rfl

theorem admitted {sale : Launchpad.Sale}
    (permitted : permit (c.factory.terms id) sale (path c actor now) (order c u w)) :
    ∃ deadline, sale.phase = .ready deadline ∧ now ≤ deadline ∧ 0 < u ∧ 0 < w ∧
      u ≤ sale.raised ∧ w ≤ sale.seed ∧ sale.sold ≤ sale.inventory := by
  unfold permit at permitted
  split at permitted
  · rename_i deadline phase
    obtain ⟨_,time,_,_,_,bp,qp,covered,funded,valid,_⟩ := of_decide_eq_true permitted
    exact ⟨deadline,phase,time,bp,qp,covered,funded,valid⟩
  · contradiction

def Retained (s v : State n) := ∀ id, (s.sales.sale id).phase = .seeded →
  v.sales.sale id = s.sales.sale id ∧ v.receipts id = s.receipts id

theorem activated (initial : Ready c s) (who : owner c s actor id)
    (before : stage c s id actor now claim = some b)
    (permitted : permit (c.factory.terms id) ((extra b id (claim.getD 0)).sale id)
      (path c actor now) (order c u w))
    (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m)
    (ran : Ledger.run auth s.ledger
      (journal c id actor (claim.getD 0) ((extra b id (claim.getD 0)).sale id) (order c u w)) = some out) :
    let next := activation s now id (extra b id (claim.getD 0)) (order c u w) m out
    Ready c next ∧ out.supply = s.ledger.supply ∧
    (∀ coin, out.balance coin c.executor = s.ledger.balance coin c.executor) ∧ Retained s next := by
  obtain ⟨idx,pool,rest,_⟩ := staged initial before
  obtain ⟨l,z,refilled,done,rfl,rfl⟩ := completed who permitted accepted ran
  obtain ⟨claims,supply,keep⟩ := topped (b := b) who refilled
  have balance := SaleInventory.posted pool who.1 claims
  have cfg := bound who now
  have sale := SaleActivation.custody balance who.1 cfg done
  have backed : Liquidity.Backed s.base s.quote l (path c actor now).vault
      (path c actor now).base (path c actor now).quote c.otherBase c.otherQuote :=
    ⟨initial.bin.toConsistent,(keep _).1.trans initial.bin.cashBase,(keep _).1.trans initial.bin.cashQuote⟩
  have bin := (SaleActivation.liquidity cfg (market c u w) backed done).1
  have effect := (SaleActivation.legs done).effects cfg
  obtain ⟨known,factory,_,_,_,_,_,vault,exec,fresh,_⟩ := who
  refine ⟨⟨sale,?_,?_⟩,?_,?_,?_⟩
  · obtain ⟨_,phase,_⟩ := admitted permitted
    rw [extra_eq] at phase
    have valid := (sale.rows id known).2
    simp only [record,ite_true] at valid
    change SaleLifecycle.Indexed _ _ (record _ id _)
    rw [extra_record]
    change (b.sale id).phase = .ready _ at phase
    apply retainedIndex idx (by rw [phase]; simp) rfl valid
  · have zero : SaleActivation.surplus (c.factory.terms id) ((extra b id (claim.getD 0)).sale id)
        (path c actor now) (order c u w) = 0 := ite_eq_right vault.symm
    rw [zero,Nat.add_zero] at bin
    exact bin
  · funext coin
    rw [(effect.executor coin).2,supply]
  · intro coin
    have left : c.executor ≠ (c.factory.terms id).factory := by rw [factory]; exact c.first.symm
    have same : z.ledger.balance coin c.executor = z.deposited.balance coin c.executor := by
      by_cases p : coin = (path c actor now).base
      · rw [p]; exact effect.treasury.2.2 _ left exec.symm
      by_cases t : coin = (path c actor now).quote
      · rw [t]; exact effect.quoteSame.2.2 _ left exec.symm
      rw [effect.after.2 _ p t]
    exact same.trans ((effect.executor coin).1.trans (keep coin).2)
  · intro j phase
    have ne : j ≠ id := by intro h; subst j; contradiction
    simp only [activation,update,extra_record]
    simp [record,ne,rest j ne]

theorem executed (initial : Ready c s)
    (budget : u ≤ s.free c.base ∧ w ≤ s.free c.quote)
    (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m)
    (ran : Ledger.run auth s.ledger (stagePair c u w ++ depositPair c u w) = some out) :
    Ready c (standalone c s now u w m out) ∧ out.supply = s.ledger.supply ∧
    (∀ coin, out.balance coin c.executor = s.ledger.balance coin c.executor) ∧
    Retained s (standalone c s now u w m out) := by
  obtain ⟨mid,fund,deposit⟩ := separate ran
  obtain ⟨bi,qi,first⟩ := AuctionSettlement.legs c.first c.distinct fund
  have backed : Liquidity.Backed s.base s.quote mid c.vault c.base c.quote c.otherBase c.otherQuote :=
    ⟨initial.bin.toConsistent,
      (bi.2.2 c.vault c.isolated.symm c.second.symm).trans initial.bin.cashBase,
      (qi.2.2 c.vault c.isolated.symm c.second.symm).trans initial.bin.cashQuote⟩
  obtain ⟨bin,_,_,bo,qo,second⟩ :=
    Liquidity.added backed (market c u w) c.second c.distinct accepted deposit
  have pool := initial.pool
  have backing := Ledger.batch_preserves auth (stagePair c u w ++ depositPair c u w) pool.backed
  rw [Ledger.commit,ran,Option.getD_some] at backing
  refine ⟨⟨⟨pool.unique,backing,pool.rows,?_⟩,initial.indexed,bin⟩,?_,?_,fun _ _ => ⟨rfl,rfl⟩⟩
  · intro coin
    change out.balance coin c.factory.account = c.protectedFunds coin + spend c s u w coin +
      (c.names.map (dueFor c.factory s.sales coin)).sum
    have funds : s.ledger.balance coin c.factory.account = c.protectedFunds coin + s.free coin +
      (c.names.map (dueFor c.factory s.sales coin)).sum := pool.balance _
    by_cases p : coin = c.base
    · subst coin
      rw [bo.2.2 _ c.first c.isolated]
      have paid := bi.1
      simp [spend,c.distinct]; omega
    by_cases t : coin = c.quote
    · subst coin
      rw [qo.2.2 _ c.first c.isolated]
      have paid := qi.1
      simp [spend,c.distinct.symm]; omega
    simp [spend,p,t,second.2 _ p t,first.2 _ p t,funds]
  · funext coin
    rw [second.1,first.1]
  · intro coin
    by_cases p : coin = c.base
    · subst coin
      exact Nat.add_right_cancel (bo.1.trans bi.2.1)
    by_cases t : coin = c.quote
    · subst coin
      exact Nat.add_right_cancel (qo.1.trans qi.2.1)
    rw [second.2 _ p t,first.2 _ p t]

structure Mint (c : Manager n) (s v : State n) (u w : Nat) (m : Terms) : Prop where
  base : 0 < u
  quote : 0 < w
  active : c.initial = c.active
  terms : Liquidity.Admitted (order c u w) s.base.reserve s.quote.reserve s.base.total m
  counters : v.totals = SeedPosted.counters s (order c u w) m
  baseSide : v.base = deposit s.base u m.fb m.minted
  quoteSide : v.quote = deposit s.quote w m.fq m.minted
  position : v.base.current.shares = s.base.current.shares + m.minted
  issued : v.base.total = s.base.total + m.minted

theorem minted {sales : Book} {receipts : Nat → Option Receipt} {free : Nat → Nat}
    (bp : 0 < u) (qp : 0 < w)
    (accepted : accept (order c u w) s.base.reserve s.quote.reserve s.base.total = some m) :
    Mint c s (update s now (order c u w) m sales receipts free out) u w m := by
  have terms := Liquidity.admission accepted
  have x : u = 0 ∨ c.initial ≥ c.active := terms.baseSide
  have y : w = 0 ∨ c.initial ≤ c.active := terms.quoteSide
  exact ⟨bp,qp,by omega,terms,rfl,rfl,rfl,rfl,rfl⟩

theorem Applied.preserved (app : Applied d c s x v a r actor i) (initial : Ready c s) :
    Ready c v ∧ v.ledger.supply = s.ledger.supply ∧
    (∀ coin, v.ledger.balance coin c.executor = s.ledger.balance coin c.executor) ∧
    Retained s v ∧ ∃ u w m, Mint c s v u w m := by
  obtain ⟨next,choice,after⟩ := app.chosen
  have ran := app.actual
  generalize ops : x.inv.ops = lines at choice
  cases choice with
  | direct who budget route accepted =>
    rw [ops] at ran
    obtain ⟨safe,supply,unchanged,rest⟩ :=
      executed (now := v.slot) initial budget accepted ran
    simp only [Liquidity.Projection.route,decide_eq_true_eq,ite_true] at route
    rw [after]
    exact ⟨safe,supply,unchanged,rest,_,_,_,
      minted route.2.2.2.1 route.2.2.2.2.1 accepted⟩
  | sale who pair before permitted accepted =>
    rw [ops] at ran
    obtain ⟨safe,supply,unchanged,rest⟩ :=
      activated initial who before permitted accepted ran
    obtain ⟨_,_,_,bp,qp,_⟩ := admitted permitted
    rw [after]
    exact ⟨safe,supply,unchanged,rest,_,_,_,minted bp qp accepted⟩

theorem Applied.direct (app : Applied d c s x v a r actor (.direct u w)) :
    actor = c.factory.account ∧ u ≤ s.free c.base ∧ w ≤ s.free c.quote ∧
    x.inv.ops = stagePair c u w ++ depositPair c u w ∧
    v.sales = s.sales ∧ v.receipts = s.receipts ∧
    v.free c.base + u = s.free c.base ∧ v.free c.quote + w = s.free c.quote ∧
    ∃ m, Mint c s v u w m := by
  obtain ⟨next,choice,after⟩ := app.chosen
  generalize ops : x.inv.ops = lines at choice
  cases choice with
  | direct who budget route accepted =>
    simp only [Liquidity.Projection.route,decide_eq_true_eq,ite_true] at route
    rw [after]
    refine ⟨who,budget.1,budget.2,rfl,rfl,rfl,?_,?_,_,minted route.2.2.2.1 route.2.2.2.2.1 accepted⟩
    · simp [standalone,update,spend,c.distinct,Nat.sub_add_cancel budget.1]
    · simp [standalone,update,spend,c.distinct.symm,Nat.sub_add_cancel budget.2]

theorem Applied.sale (app : Applied d c s x v a r actor (.sale id claim)) (initial : Ready c s) :
    id ∈ c.names ∧ actor = (c.factory.terms id).owner ∧ (s.sales.sale id).phase ≠ .seeded ∧
    (v.sales.sale id).phase = .seeded ∧ v.sales.table.index id = 0 ∧ v.free = s.free ∧
    (v.sales.sale id).inventory = (s.sales.sale id).inventory + claim.getD 0 ∧
    ∃ u w m released, c.plans id = some (u,w) ∧ Mint c s v u w m ∧
      v.receipts id = some ⟨u,w,m.minted,released⟩ ∧
      (v.sales.sale id).seed + w = (s.sales.sale id).seed ∧
      released + u = (s.sales.sale id).raised ∧
      x.inv.ops = refill c id actor (claim.getD 0) ++ (stagePair c u w ++ (depositPair c u w ++
        leg c.factory.account (c.factory.terms id).treasury c.base released)) ∧
      (∀ amount, claim = some amount →
        finalize c.factory s.ledger s.sales id (path c actor v.slot) (order c u w) s.base s.quote
          amount x.inv.auth x.inv.auth x.inv.auth = some (v.ledger,v.sales,m.minted)) := by
  obtain ⟨next,choice,after⟩ := app.chosen
  have ran := app.actual
  have ready := (app.preserved initial).1
  generalize ops : x.inv.ops = lines at choice
  cases choice with
  | @sale _ _ u w b m who pair before permitted accepted =>
    rw [ops] at ran
    obtain ⟨_,_,_,raised,seed,inventory⟩ := staged initial before
    obtain ⟨_,_,_,bp,qp,covered,enough,_⟩ := admitted permitted
    obtain ⟨_,payment,_⟩ := SaleActivation.guards permitted
    have phase : (v.sales.sale id).phase = .seeded := by
      rw [after]; simp [activation,update,record,seeded]
    have gone : v.sales.table.index id = 0 := by
      have live := ready.indexed.lookup id
      grind
    have fresh := who.2.2.2.2.2.2.2.2.2.1
    refine ⟨who.1,who.2.2.1,fresh,phase,gone,by rw [after]; rfl,?_,u,w,m,
      proceeds ((extra b id (claim.getD 0)).sale id) (order c u w),pair,?_,?_,?_,?_,?_,?_⟩
    · rw [after]; simp [activation,update,record,seeded,extra_eq,inventory]
    · rw [after]; exact minted bp qp accepted
    · rw [after]; simp [activation,update,order]
    · rw [extra_eq] at enough
      rw [after]
      simpa [activation,update,record,seeded,extra_eq,order,seed] using Nat.sub_add_cancel enough
    · rw [extra_eq] at covered
      simpa [proceeds,extra_eq,order,raised] using Nat.sub_add_cancel covered
    · rw [journal,payment]; rfl
    · intro amount eq
      subst claim
      obtain ⟨l,z,refill,done,final,units⟩ := completed who permitted accepted ran
      have claims := (topped (b := b) who refill).1
      simp only [Option.getD_some] at claims
      simp only [stage] at before
      simp only [finalize,path,bind,before,Option.bind_some,claims]
      rw [after]
      simp only [activation,update]
      simp only [path,Option.getD_some] at done
      simp only [Option.getD_some,done,Option.bind_some,final,units]

structure History (c : Manager n) (start z : State n) : Prop where
  supply : z.ledger.supply = start.ledger.supply
  executor : ∀ coin, z.ledger.balance coin c.executor = start.ledger.balance coin c.executor
  clock : start.slot ≤ z.slot
  retained : Retained start z
  shares : z.base.current.shares + start.totals.shares = start.base.current.shares + z.totals.shares
  issued : z.base.total + start.totals.shares = start.base.total + z.totals.shares
  count : start.totals.count ≤ z.totals.count

theorem History.refl (c : Manager n) (s : State n) : History c s s :=
  ⟨rfl,fun _ => rfl,Nat.le_refl _,fun _ _ => ⟨rfl,rfl⟩,rfl,rfl,Nat.le_refl _⟩

theorem History.extend (old : History c start s) (app : Applied d c s x v a r actor i)
    (initial : Ready c s) : History c start v := by
  obtain ⟨_,supply,same,kept,u,w,m,receipt⟩ := app.preserved initial
  refine ⟨supply.trans old.supply,fun j => (same j).trans (old.executor j),
    Nat.le_trans old.clock app.clock.1,?_,?_,?_,?_⟩
  · intro j phase
    obtain ⟨row,info⟩ := old.retained j phase
    obtain ⟨later,saved⟩ := kept j (by rw [row]; exact phase)
    exact ⟨later.trans row,saved.trans info⟩
  · rw [receipt.counters,receipt.position]
    have := old.shares
    dsimp only [counters]; omega
  · rw [receipt.counters,receipt.issued]
    have := old.issued
    dsimp only [counters]; omega
  · rw [receipt.counters]
    exact Nat.le.step old.count

theorem Applied.no_repeat (app : Applied d c s x v a r actor (.sale id claim)) (initial : Ready c s)
    (later : History c v z) {y : MultiSigner.Call n} {target : State n} {permit : Approval n}
    {route : Route} {payer : Fin n} {amount : Option Nat} (last : Ready c z) :
    ¬ Applied d c z y target permit route payer (.sale id amount) := by
  intro again
  have seeded := (app.sale initial).2.2.2.1
  have row := (later.retained id seeded).1
  exact (again.sale last).2.2.1 (by rw [row]; exact seeded)

structure At (c : Manager n) (start s : State n) (l : Ledger.State n) : Prop where
  ready : Ready c s
  history : History c start s
  ledger : s.ledger = l

theorem advance (d : Policy n) (c : Manager n) (start : State n)
    (s v : State n) (x : MultiSigner.Call n) (l t : Ledger.State n)
    (prior : At c start s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some t)
    (ok : step d c s (batch x) = some v) : At c start v t := by
  rw [← prior.ledger] at ran
  obtain ⟨same,_,_,_,_,app⟩ := applied ran ok
  exact ⟨(app.preserved prior.ready).1,prior.history.extend app prior.ready,same⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)}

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
      Applied d c u x v a route actor i ∧ History c v z

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (eq : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c start) (advance d c start) ⟨initial,.refl _ _,rfl⟩ eq
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    have after := advance d c start _ _ _ _ _ before active ran one
    have later := PostedHistory.preserves (At c v) (advance d c v)
      ⟨after.ready,.refl _ _,after.ledger⟩ last
    rw [← before.ledger] at ran
    obtain ⟨_,a,route,actor,i,app⟩ := applied ran one
    exact ⟨u,v,a,route,actor,i,first,one,last,before,after,app,later.history⟩

end SoraSwap.SeedPosted
