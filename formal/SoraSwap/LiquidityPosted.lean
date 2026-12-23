/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetScope
import SoraSwap.LiquidityHistory

/-!
The finite audit supplies a stable allocation of position names to bin and
right-indexed slot, and of each slot to its first owner. A newly observed
deposit has to use the next slot, or refer to an existing row for that
same owner. The launchpad slot is reserved. Every payment must agree with
the evolving physical bin books, including retired rows.
-/
namespace SoraSwap.LiquidityPosted
open AssetIntent (Ticket)
open AssetPermit (Approval)
open PostedHistory (Policy Batch Approved lookup lookup_iff batch posted scan)
open Liquidity (Side Request Terms)
open Liquidity.Projection (accept deposit withdraw collectPair pair sized)
open LiquidityHistory (Config History Row fresh ensureKeys redeemKeys redeemIndex)
open BinCache.Projection (ensure)
open SwapHistory (Market)
open MultiSigner (Step ledger)

structure State (n : Nat) where
  market : Market n
  now : SwapHistory.State n

variable {n : Nat}

def State.ledger (s : State n) := s.now.ledger

def reserved := "launchpad_executor"

structure Manager (n : Nat) where
  pool : SwapPosted.Pool n
  cfg : Config n
  identify : String → Option (Int × Nat)
  name : Int → Nat → String
  inverse : ∀ raw k j, identify raw = some (k,j) → name k j = raw
  launch : identify reserved = some (cfg.initial,cfg.reservedSlot)
  assetOps : Ticket → Bool
  base : cfg.baseTick = SwapArithmetic.Projection.tick pool.terms.baseScale
  quote : cfg.quoteTick = SwapArithmetic.Projection.tick pool.terms.quoteScale

inductive Route
  | add | collect | remove | seed | launch
  deriving DecidableEq

def Route.name : Route → String
  | .add => "dlmm.dlmm_pool.add_position_liquidity"
  | .collect => "dlmm.dlmm_pool.collect_position_fees"
  | .remove => "dlmm.dlmm_pool.remove_position_liquidity"
  | .seed => "dlmm.dlmm_pool.seed_bin"
  | .launch => "dlmm.dlmm_pool.seed_launchpad_liquidity"

def Route.signature (r : Route) : AssetABI.Signature :=
  ⟨r.name,match r with
    | .add => [⟨"position_id",.name⟩,⟨"bin_id",.integer⟩,⟨"base_amount",.quantity⟩,
        ⟨"quote_amount",.quantity⟩,⟨"min_shares_out",.quantity⟩]
    | .collect => [⟨"position_id",.name⟩]
    | .remove => [⟨"position_id",.name⟩,⟨"shares",.quantity⟩]
    | .seed => [⟨"position_id",.name⟩,⟨"bin_id",.integer⟩,⟨"base_amount",.quantity⟩,
        ⟨"quote_amount",.quantity⟩]
    | .launch => [⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩]⟩

def routes : List Route := [.add,.collect,.remove,.seed,.launch]

def route (name : String) := routes.find? fun r => decide (r.name = name)

theorem named (r : Route) : route r.name = some r := by cases r <;> decide +kernel

theorem coverage :
    (AssetSignatures.all.filter fun s => s.root.startsWith "dlmm." && (SwapIntent.route s.root).isNone) =
      routes.map Route.signature := by decide +kernel

theorem signature {r : Route} {sig : AssetABI.Signature} (mem : sig ∈ AssetSignatures.all)
    (name : sig.root = r.name) : sig = r.signature := by
  have hit : sig ∈ AssetSignatures.all.filter (fun s => decide (s.root = r.name)) :=
    List.mem_filter.mpr ⟨mem,decide_eq_true name⟩
  have only : AssetSignatures.all.filter (fun s => decide (s.root = r.name)) = [r.signature] := by
    cases r <;> decide +kernel
  rwa [only,List.mem_singleton] at hit

inductive Change
  | add (bin : Int) (base quote minimum : Nat) (launch : Bool)
  | remove (shares : Nat)
  | collect

def Change.creates : Change → Bool
  | .add .. => true
  | _ => false

def quantity (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.quantity
def number (t : Ticket) (field : String) := (t.args.lookup field).bind AssetNumber.integer

def read (c : Manager n) (t : Ticket) : Route → Option (String × Change)
  | .add => do
    return (← t.args.lookup "position_id",.add (← number t "bin_id") (← quantity t "base_amount")
      (← quantity t "quote_amount") (← quantity t "min_shares_out") false)
  | .seed => do
    return (← t.args.lookup "position_id",.add (← number t "bin_id") (← quantity t "base_amount")
      (← quantity t "quote_amount") 0 false)
  | .launch => do
    return (reserved,.add c.cfg.initial (← quantity t "amount_in") (← quantity t "min_out") 0 true)
  | .remove => do return (← t.args.lookup "position_id",.remove (← quantity t "shares"))
  | .collect => do return (← t.args.lookup "position_id",.collect)

variable {c : Manager n} {s z start : State n} {k : Int} {j : Nat} {raw : String}
  {t : Ticket} {r : Route} {change : Change} {actor : Fin n} {ops : List (Ledger.Op n)}

def Fields (c : Manager n) (t : Ticket) (raw : String) : Route → Change → Prop
  | .add,.add b x y m false => t.args.lookup "position_id" = some raw ∧
    t.args.lookup "bin_id" = some b.repr ∧ t.args.lookup "base_amount" = some (AssetNumber.magnitude x) ∧
    t.args.lookup "quote_amount" = some (AssetNumber.magnitude y) ∧
    t.args.lookup "min_shares_out" = some (AssetNumber.magnitude m)
  | .seed,.add b x y m false => t.args.lookup "position_id" = some raw ∧
    t.args.lookup "bin_id" = some b.repr ∧ t.args.lookup "base_amount" = some (AssetNumber.magnitude x) ∧
    t.args.lookup "quote_amount" = some (AssetNumber.magnitude y) ∧ m = 0
  | .launch,.add b x y m true => raw = reserved ∧ b = c.cfg.initial ∧
    t.args.lookup "amount_in" = some (AssetNumber.magnitude x) ∧
    t.args.lookup "min_out" = some (AssetNumber.magnitude y) ∧ m = 0
  | .remove,.remove q => t.args.lookup "position_id" = some raw ∧
    t.args.lookup "shares" = some (AssetNumber.magnitude q)
  | .collect,.collect => t.args.lookup "position_id" = some raw
  | _,_ => False

private theorem qty {field : String} {q : Nat} (ok : quantity t field = some q) :
    t.args.lookup field = some (AssetNumber.magnitude q) := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := AssetNumber.quantity_exact parse
  rwa [eq]

private theorem bin {field : String} (ok : number t field = some k) :
    t.args.lookup field = some k.repr := by
  obtain ⟨_,h,parse⟩ := Option.bind_eq_some_iff.mp ok
  rwa [(AssetNumber.integer_exact.mp parse).2]

theorem fields (ok : read c t r = some (raw,change)) : Fields c t raw r change := by
  cases r with
  | add =>
    obtain ⟨_,id,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,b,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,x,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,y,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,m,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨id,bin b,qty x,qty y,qty m⟩
  | seed =>
    obtain ⟨_,id,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,b,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,x,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,y,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨id,bin b,qty x,qty y,rfl⟩
  | launch =>
    obtain ⟨_,x,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,y,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨rfl,rfl,qty x,qty y,rfl⟩
  | remove =>
    obtain ⟨_,id,h⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,q,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact ⟨id,qty q⟩
  | collect =>
    obtain ⟨_,id,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact id

/-- Split a position book at a slot counted from the oldest end. This
    records both halves, so updating the position cannot drop a neighbor. -/
def cut (b : BinLedger.Bin) (i : Nat) :
    Option {d : Side // d.bin = b ∧ d.right.length = i} := do
  let xs := b.positions.reverse
  if bound : i < xs.length then
    match found : xs.drop i with
    | [] => none
    | p :: rest =>
      return ⟨⟨b.reserve,b.pot,b.growth,b.total,rest.reverse,p,(xs.take i).reverse⟩,by
        have both := List.take_append_drop i xs
        rw [found] at both
        have eq := congrArg List.reverse both
        rw [List.reverse_append,List.reverse_cons,List.append_assoc] at eq
        have split : rest.reverse ++ p :: (xs.take i).reverse = b.positions := by
          rw [← List.reverse_reverse b.positions]
          exact eq
        exact ⟨by simp only [Side.bin,split],
          by rw [List.length_reverse,List.length_take_of_le (Nat.le_of_lt bound)]⟩⟩
  else none

structure Pick (c : Manager n) (s : State n) (actor : Fin n) (raw : String) (change : Change) where
  key : Int
  slot : Nat
  state : SwapHistory.State n
  base : Side
  quote : Side
  located : c.identify raw = some (key,slot)
  owner : c.cfg.owner key slot = actor
  outside : actor ≠ s.market.vault
  row : Row s.market state key base quote
  index : base.right.length = slot
  staged : state = s.now ∨
    (change.creates = true ∧ slot = (s.now.inventory key true).positions.length ∧ state = fresh s.now key)

def pick (c : Manager n) (s : State n) (actor : Fin n) (raw : String) (change : Change) :
    Option (Pick c s actor raw change) := do
  let ⟨(k,i),loc⟩ ← (c.identify raw).attach
  if ok : k ∈ s.market.keys ∧ c.cfg.owner k i = actor ∧ actor ≠ s.market.vault then
    let staged := if change.creates = true ∧ i = (s.now.inventory k true).positions.length
      then fresh s.now k else s.now
    let ⟨b,base⟩ ← cut (staged.inventory k true) i
    let ⟨q,quote⟩ ← cut (staged.inventory k false) i
    return ⟨k,i,staged,b,q,loc,ok.2.1,ok.2.2,⟨ok.1,base.1.symm,quote.1.symm,
      base.2.trans quote.2.symm⟩,base.2,by
        unfold staged
        split
        · rename_i h
          exact .inr ⟨h.1,h.2,rfl⟩
        · exact .inl rfl⟩
  else none

variable {p : Pick c s actor raw change}

theorem Pick.owned (p : Pick c s actor raw change) :
    c.cfg.owner p.key p.base.right.length = actor := by rw [p.index,p.owner]

theorem Pick.unique {v : State n} {other : Fin n} {action : Change}
    (p : Pick c s actor raw change) (u : Pick c v other raw action) :
    p.key = u.key ∧ p.slot = u.slot ∧ actor = other := by
  obtain ⟨same,eq⟩ := Prod.mk.inj (Option.some.inj (p.located.symm.trans u.located))
  exact ⟨same,eq,by rw [← p.owner,← u.owner,same,eq]⟩

theorem Pick.reservation (p : Pick c s actor raw change) :
    raw = reserved ↔ p.key = c.cfg.initial ∧ p.slot = c.cfg.reservedSlot := by
  constructor
  · intro eq
    subst raw
    exact Prod.mk.inj (Option.some.inj (p.located.symm.trans c.launch))
  · rintro ⟨hk,hi⟩
    rw [← c.inverse _ _ _ p.located,hk,hi,c.inverse _ _ _ c.launch]

theorem Pick.previous (p : Pick c s actor raw change) :
    p.state.ledger = s.ledger := by
  rcases p.staged with prior | ⟨_,_,prior⟩ <;> rw [prior] <;> rfl

theorem Pick.history (p : Pick c s actor raw change)
    (old : History c.cfg c.pool.market s.market s.now) :
    History c.cfg c.pool.market s.market p.state := by
  rcases p.staged with prior | ⟨_,slot,prior⟩
  · rwa [prior]
  · rw [prior]
    exact .allocate old p.row.key (by rw [← slot,p.owner]; exact p.outside)

def request (c : Manager n) (a : SwapHistory.State n) (k : Int)
    (x y minimum price : Nat) : Request :=
  ⟨x,y,c.cfg.baseTick,c.cfg.quoteTick,price,c.pool.terms.fee,c.pool.terms.liquidityCap,
    minimum,k,a.cache.active⟩

def legs (m : Market n) (src dst : Fin n) (x y : Nat) :=
  pair src dst (m.asset true) (m.asset false) x y

/-- A transition describes the bin edit, lifecycle change and exact packet
    of transfers, in base-then-quote order with zero payments omitted. -/
inductive Effect (p : Pick c s actor raw change) (ops : List (Ledger.Op n)) : State n → Prop where
  | add {x y minimum price : Nat} {launch : Bool} {idx : BinCache.Pool}
      {t : Terms} {after : Ledger.State n}
      (kind : change = .add p.key x y minimum launch)
      (call : LiquidityHistory.Deposit c.cfg p.state idx p.base.right.length
        (request c p.state p.key x y minimum price) actor launch)
      (terms : accept (request c p.state p.key x y minimum price)
        p.base.reserve p.quote.reserve p.base.total = some t)
      (size : sized (p.base.current.shares + t.minted) = true)
      (order : ops = legs s.market actor s.market.vault x y)
      (run : Ledger.run s.market.auth s.ledger ops = some after) :
      Effect p ops ⟨ensureKeys s.market p.key p.row.key,
        LiquidityHistory.posted p.state p.key (deposit p.base x t.fb t.minted).bin
          (deposit p.quote y t.fq t.minted).bin idx after⟩
  | remove {shares : Nat} {idx : BinCache.Pool} {x y : Side × Nat} {after : Ledger.State n}
      (kind : change = .remove shares)
      (index : redeemIndex p.state.cache p.key shares p.base.total = some idx)
      (outputs : withdraw p.base p.quote shares c.cfg.baseTick c.cfg.quoteTick = some (x,y))
      (order : ops = legs s.market s.market.vault actor x.2 y.2)
      (run : Ledger.run s.market.auth s.ledger ops = some after) :
      Effect p ops ⟨redeemKeys s.market p.key shares p.base.total,
        LiquidityHistory.posted p.state p.key x.1.bin y.1.bin idx after⟩
  | collect {x y : Side × Nat} {after : Ledger.State n}
      (kind : change = .collect)
      (outputs : collectPair p.base p.quote c.cfg.baseTick c.cfg.quoteTick = (x,y))
      (order : ops = legs s.market s.market.vault actor x.2 y.2)
      (run : Ledger.run s.market.auth s.ledger ops = some after) :
      Effect p ops ⟨s.market,LiquidityHistory.posted p.state p.key x.1.bin y.1.bin p.state.cache after⟩

def execute (p : Pick c s actor raw change) (ops : List (Ledger.Op n)) :
    Option {z : State n // Effect p ops z} := do
  let ⟨after,run⟩ ← (Ledger.run s.market.auth s.ledger ops).attach
  match kind : change with
  | .add k x y minimum launch =>
    let ⟨idx,ensured⟩ ← (ensure p.state.cache p.key).attach
    let ⟨price,cached⟩ ← (idx.cache p.key).attach
    let r := request c p.state p.key x y minimum price
    let ⟨t,terms⟩ ← (accept r p.base.reserve p.quote.reserve p.base.total).attach
    if ok : k = p.key ∧ Liquidity.Projection.route launch
        (decide (p.key = c.cfg.initial ∧ p.slot = c.cfg.reservedSlot))
        actor c.cfg.executor c.cfg.initial r = true ∧ sized (p.base.current.shares + t.minted) = true ∧
        ops = legs s.market actor s.market.vault x y then
      return ⟨_,Effect.add (p := p) (idx := idx) (price := price) (kind.trans (congrArg (fun b => Change.add b x y minimum launch) ok.1))
        ⟨p.owned,by rw [p.index]; exact ok.2.1,rfl,ensured,cached,rfl,rfl,c.pool.terms.valid⟩
        terms ok.2.2.1 ok.2.2.2 run⟩
    else none
  | .remove shares =>
    let ⟨idx,index⟩ ← (redeemIndex p.state.cache p.key shares p.base.total).attach
    let ⟨(x,y),outputs⟩ ← (withdraw p.base p.quote shares c.cfg.baseTick c.cfg.quoteTick).attach
    if order : ops = legs s.market s.market.vault actor x.2 y.2 then
      return ⟨_,Effect.remove kind index outputs order run⟩
    else none
  | .collect =>
    let out := collectPair p.base p.quote c.cfg.baseTick c.cfg.quoteTick
    if order : ops = legs s.market s.market.vault actor out.1.2 out.2.2 then
      return ⟨_,Effect.collect (p := p) (x := out.1) (y := out.2) kind rfl order run⟩
    else none

theorem Effect.ledger (ok : Effect p ops z) : Ledger.run s.market.auth s.ledger ops = some z.ledger := by
  cases ok <;> assumption

theorem Effect.history (ok : Effect p ops z) (old : History c.cfg c.pool.market s.market s.now) :
    History c.cfg c.pool.market z.market z.now := by
  have prior := p.history old
  cases ok with
  | add kind call terms size order run =>
    exact .deposit prior p.row call terms size p.outside (by rw [p.previous]; rw [order] at run; exact run)
  | remove kind index outputs order run =>
    exact .redeem prior p.row p.owned index outputs p.outside (by rw [p.previous]; rw [order] at run; exact run)
  | collect kind outputs order run =>
    exact .claim prior p.row p.owned outputs p.outside (by rw [p.previous]; rw [order] at run; exact run)

def pool (c : Manager n) (s : State n) := {c.pool with market := s.market}

def allowed (name : String) := (SwapIntent.route name).isSome || (route name).isSome

def step (d : Policy n) (c : Manager n) (s : State n) (b : Batch n) : Option (State n) := do
  if (SwapIntent.route b.name).isSome then
    return ⟨s.market,← SwapPosted.step d (pool c s) s.now b⟩
  else
    let a ← lookup d b
    let r ← route b.name
    let actor ← d.resolve.account (d.users a.ticket.key).account
    let (raw,change) ← read c a.ticket r
    if a.ticket.address = c.pool.poolAddress ∧ c.assetOps a.ticket then
      let p ← pick c s actor raw change
      let out ← execute p b.ops
      return out.val
    else none

theorem scope {book : List (Approval n)} {users other : MultiSigner.Directory}
    (same : AssetScope.Agree book users other) (network : CanonicalRequest.Bytes)
    (ρ : AssetInstruction.Resolution n) (c : Manager n) :
    step ⟨network,users,ρ,book⟩ c = step ⟨network,other,ρ,book⟩ c := by
  funext u b
  simp only [step,AssetScope.swaps same network ρ,AssetScope.approval same network ρ]
  cases eq : lookup ⟨network,other,ρ,book⟩ b with
  | none => rfl
  | some y =>
    obtain ⟨_,_,_,_,issued⟩ := lookup_iff.mp eq
    simp only [Option.bind_eq_bind,Option.bind_some,(same y issued.record.1).1]

variable {d : Policy n} {x : MultiSigner.Call n} {a : Approval n}
  {pop : SignerTimeline.Population} {xs : List (Step pop n)}

theorem recognized {b : Batch n} (ok : step d c s b = some z) :
    ∃ a, lookup d b = some a ∧ N3xIntent.route b.name = none := by
  unfold step at ok
  split at ok
  · obtain ⟨_,call,_⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,found,rest⟩ := Option.bind_eq_some_iff.mp call
    obtain ⟨r,which,_⟩ := Option.bind_eq_some_iff.mp rest
    have hit := List.find?_some which
    refine ⟨a,found,?_⟩
    rw [← of_decide_eq_true hit]
    cases r <;> decide +kernel
  · obtain ⟨a,found,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,which,_⟩ := Option.bind_eq_some_iff.mp rest
    have hit := List.find?_some which
    refine ⟨a,found,?_⟩
    rw [← of_decide_eq_true hit]
    cases r <;> decide +kernel

structure Edited (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n)
    (z : State n) (a : Approval n) (r : Route) (actor : Fin n) (raw : String) (change : Change)
    (p : Pick c s actor raw change) : Prop where
  approved : Approved d (batch x) a
  entry : x.inv.entry.name = r.name
  signature : a.ticket.signature = r.signature
  address : a.ticket.fields "contract_address" = some c.pool.poolAddress
  authority : (a.ticket.fields "authority").bind d.resolve.account = some actor
  grant : c.assetOps a.ticket = true
  parsed : read c a.ticket r = some (raw,change)
  fields : Fields c a.ticket raw r change
  effect : Effect p x.inv.ops z

inductive Applied (d : Policy n) (c : Manager n) (s : State n) (x : MultiSigner.Call n) :
    State n → Prop where
  | edit {z : State n} {a : Approval n} {r : Route} {actor : Fin n} {raw : String}
      {change : Change} {p : Pick c s actor raw change}
      (checked : Edited d c s x z a r actor raw change p) : Applied d c s x z
  | swap {u : SwapHistory.State n} {a : Approval n} {r : SwapIntent.Route} {q : SwapIntent.Quote n}
      (approved : Approved d (batch x) a) (fixed : SwapPosted.Fixed (pool c s) r a.ticket)
      (price : SwapContinuity.Applied ((pool c s).policy d) s.now (SwapPosted.item (batch x) a) u a r q) :
      Applied d c s x ⟨s.market,u⟩

def Ready (c : Manager n) (s : State n) : Prop :=
  Ledger.Backed c.pool.market.initial ∧ History c.cfg c.pool.market s.market s.now

theorem applied (initial : Ready c s) (ok : step d c s (batch x) = some z) :
    Applied d c s x z := by
  unfold step at ok
  split at ok
  · obtain ⟨u,call,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,_,_,approved,fixed,price⟩ := SwapPosted.applied
      (LiquidityHistory.preserved initial.2).sound.toSound call
    exact .swap approved fixed price
  · obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨raw,change⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    split at rest
    · rename_i valid
      obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨⟨u,move⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨_,_,_,root,issued⟩ := lookup_iff.mp look
      have hit := List.find?_some path
      have name : (batch x).name = r.name := (of_decide_eq_true hit).symm
      exact .edit (p := p) (a := a) (r := r) ⟨lookup_iff.mp look,name,
        signature issued.valid.declared (root.trans name),by rw [issued.valid.address,valid.1],
        by rw [issued.valid.authority]; exact who,valid.2,input,fields input,move⟩
    · contradiction

theorem Applied.advance (app : Applied d c s x z) (initial : Ready c s) :
    Ready c z ∧ Ledger.run s.market.auth s.ledger x.inv.ops = some z.ledger := by
  cases app with
  | edit checked => exact ⟨⟨initial.1,checked.effect.history initial.2⟩,checked.effect.ledger⟩
  | swap _ _ price =>
    have next := price.extend (LiquidityHistory.preserved initial.2).sound.toSound .first
    exact ⟨⟨initial.1,.swaps initial.2 next⟩,price.ledger⟩

def At (c : Manager n) (s : State n) (l : Ledger.State n) : Prop :=
  Ready c s ∧ s.ledger = l

theorem advance (d : Policy n) (c : Manager n)
    (s z : State n) (x : MultiSigner.Call n) (l u : Ledger.State n)
    (prior : At c s l) (_ : x.inv.ops ≠ [])
    (ran : Ledger.run x.inv.auth l x.inv.ops = some u)
    (ok : step d c s (batch x) = some z) : At c z u := by
  obtain ⟨ready,rfl⟩ := prior
  obtain ⟨next,run⟩ := (applied ready ok).advance ready
  exact ⟨next,SwapPosted.same_run run ran⟩

structure Checked (d : Policy n) (c : Manager n) (start : State n)
    (xs : List (Step pop n)) (z : State n) : Prop where
  closing : At c z (ledger start.ledger xs)
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d c) start (posted start.ledger l) = some v ∧
      scan (step d c) v (posted (ledger start.ledger l) r) = some z ∧
      At c v (ledger start.ledger l)
  each : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v, scan (step d c) start (posted start.ledger l) = some u ∧
      step d c u (batch x) = some v ∧ scan (step d c) v (posted t r) = some z ∧
      At c u (ledger start.ledger l) ∧ At c v t ∧ Applied d c u x v

theorem verified (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z) :
    Checked d c start xs z := by
  have keep := fun {ys : List (Step pop n)} {w : State n}
      (run : scan (step d c) start (posted start.ledger ys) = some w) =>
    PostedHistory.preserves (At c) (advance d c) ⟨initial,rfl⟩ run
  refine ⟨keep ok,?_,?_⟩
  · intro l r split
    obtain ⟨v,first,last⟩ := PostedHistory.cut ok split
    exact ⟨v,first,last,keep first⟩
  · intro l x r t split ran active
    obtain ⟨u,v,first,one,last⟩ := PostedHistory.atCall ok split ran active
    have before := keep first
    exact ⟨u,v,first,one,last,before,advance d c u v x _ _ before active ran one,
      applied before.1 one⟩

theorem At.accounting {l : Ledger.State n} (atState : At c s l) :
    Ledger.Backed l ∧ AuctionSettlement.Frame c.pool.market.initial l
        (c.pool.market.asset true) (c.pool.market.asset false) ∧
    ∀ d, let venue := c.pool.market
      let asset := venue.asset d
      let bins := SwapHistory.book venue.keys s.now.inventory d
      l.balance asset venue.vault = venue.initial.balance asset venue.vault + BinLedger.assets bins ∧
      venue.initial.balance asset venue.vault * BinFees.scale + BinLedger.obligations bins ≤
        l.balance asset venue.vault * BinFees.scale ∧
      l.supply asset = venue.initial.supply asset ∧
      ∀ k ∈ venue.keys, (s.now.cache.cache k).isSome = true ↔ 0 < (s.now.inventory k d).total := by
  obtain ⟨⟨backed,h⟩,rfl⟩ := atState
  have prior := LiquidityHistory.preserved h
  refine ⟨LiquidityHistory.ledger_backed h backed,?_,?_⟩
  · have frame := prior.frame
    rw [prior.asset,prior.initial] at frame
    exact frame
  · intro d
    obtain ⟨_,cash,owed,supply⟩ := LiquidityHistory.custody h d
    exact ⟨cash,owed,supply,fun k key => LiquidityHistory.membership h (prior.keys.symm ▸ key) d⟩

/-- One slot cannot be claimed by two distinct names, including fresh
    deposits. The same name always determines the same owner and bin. -/
theorem Pick.same_slot {v : State n} {who : Fin n} {other : String} {act : Change}
    (p : Pick c s actor raw change) (u : Pick c v who other act) :
    (p.key = u.key ∧ p.slot = u.slot) ↔ raw = other := by
  constructor
  · rintro ⟨k,j⟩
    rw [← c.inverse _ _ _ p.located,← c.inverse _ _ _ u.located,k,j]
  · intro same
    subst other
    exact ⟨(p.unique u).1,(p.unique u).2.1⟩

theorem Effect.deposit {bin : Int} {x y minimum : Nat} {launch : Bool}
    {p : Pick c s actor raw (.add bin x y minimum launch)}
    (effect : Effect p ops z) (initial : Ready c s) :
    bin = p.key ∧ (launch = true ↔ raw = reserved) ∧
    (launch = true → actor = c.cfg.executor ∧ p.key = c.cfg.initial ∧ 0 < x ∧ 0 < y ∧ minimum = 0) ∧
    ops = legs s.market actor s.market.vault x y ∧
    AuctionSettlement.Paid s.ledger z.ledger actor s.market.vault (s.market.asset true) x ∧
    AuctionSettlement.Paid s.ledger z.ledger actor s.market.vault (s.market.asset false) y ∧
    ∃ price t, z.now.cache.cache p.key = some price ∧
      Liquidity.Admitted (request c p.state p.key x y minimum price) p.base.reserve p.quote.reserve
        p.base.total t ∧ 0 < t.minted ∧ minimum ≤ t.minted ∧
      (z.now.inventory p.key true).total = p.base.total + t.minted ∧
      ∃ position, LiquidityHistory.lookup z.now p.key true p.slot = some position ∧
        position.shares = p.base.current.shares + t.minted := by
  have safe := (LiquidityHistory.preserved (p.history initial.2)).sound
  cases effect with
  | @add a b m price via idx t after kind call terms size order run =>
    obtain ⟨hk,hx,hy,hm,hl⟩ := Change.add.inj kind
    subst x y minimum launch
    obtain ⟨good,bound,executor⟩ :=
      LiquidityHistory.deposit_terms safe p.base.right.length call
    have reservedEq : via = true ↔ raw = reserved := by
      rw [bound,p.reservation,← p.index]
      rfl
    have paid := Liquidity.added (LiquidityHistory.backed safe p.row) good p.outside
      s.market.distinct terms (by rw [p.previous]; rw [order] at run; exact run)
    have admitted := Liquidity.admission terms
    rw [p.previous] at paid
    refine ⟨hk,reservedEq,executor,order,paid.2.2.2.1,paid.2.2.2.2.1,
      price,t,call.price,admitted,admitted.positive,admitted.minimum,?_,?_⟩
    · simp only [LiquidityHistory.posted,LiquidityHistory.store,ite_true,Side.bin,deposit]
      rfl
    · let left := deposit p.base a t.fb t.minted
      let right := deposit p.quote b t.fq t.minted
      have row : Row (ensureKeys s.market p.key p.row.key)
          (LiquidityHistory.posted p.state p.key left.bin right.bin idx after) p.key left right :=
        ⟨p.row.key,by simp [LiquidityHistory.posted,LiquidityHistory.store],
          by simp [LiquidityHistory.posted,LiquidityHistory.store],p.row.slot⟩
      exact ⟨left.current,p.index ▸ (LiquidityHistory.select row).1,paid.2.2.1⟩
  | remove kind | collect kind => contradiction

def Released (p : Pick c s actor raw change) (x y : Side × Nat) (z : State n) :=
  Liquidity.PaidOut p.base p.quote x y s.ledger z.ledger s.market.vault actor
    (s.market.asset true) (s.market.asset false)
    (LiquidityHistory.rest s.market p.state p.key true)
    (LiquidityHistory.rest s.market p.state p.key false)

theorem Effect.removal {q : Nat} {p : Pick c s actor raw (.remove q)}
    (effect : Effect p ops z) (initial : Ready c s) :
    ∃ x y, withdraw p.base p.quote q c.cfg.baseTick c.cfg.quoteTick = some (x,y) ∧
      ops = legs s.market s.market.vault actor x.2 y.2 ∧ Released p x y z ∧
      0 < x.2 + y.2 ∧ c.cfg.baseTick ∣ x.2 ∧ c.cfg.quoteTick ∣ y.2 ∧
      x.1.total + q = p.base.total ∧ x.1.current.shares + q = p.base.current.shares ∧
      (q = p.base.total → z.now.cache.cache p.key = none ∧
        x.1.reserve = 0 ∧ y.1.reserve = 0 ∧
        x.1.current.credit + x.2 = (BinFees.settle p.base.growth p.base.current).credit + p.base.reserve ∧
        y.1.current.credit + y.2 = (BinFees.settle p.quote.growth p.quote.current).credit + p.quote.reserve) := by
  have safe := (LiquidityHistory.preserved (p.history initial.2)).sound
  have live := LiquidityHistory.membership (k := p.key) (effect.history initial.2)
  cases effect with
  | @remove shares idx x y after kind index outputs order run =>
    cases kind
    have paid := Liquidity.withdrawn (LiquidityHistory.backed safe p.row) p.outside.symm
      s.market.distinct c.cfg.basePositive c.cfg.quotePositive outputs
      (by rw [p.previous]; rw [order] at run; exact run)
    rw [p.previous] at paid
    obtain ⟨enough,pos,xb,yb,total,balance,last⟩ := paid
    refine ⟨x,y,outputs,order,enough,pos,xb,yb,total,balance,fun all => ⟨?_,last all⟩⟩
    have key : p.key ∈ (redeemKeys s.market p.key q p.base.total).keys := by
      unfold redeemKeys
      split <;> exact p.row.key
    have current := live key true
    simp only [LiquidityHistory.posted,LiquidityHistory.store,ite_true,Side.bin] at current
    change idx.cache p.key = none
    cases h : idx.cache p.key with
    | none => rfl
    | some price =>
      have pos := current.mp (by rw [h]; rfl)
      omega
  | add kind | collect kind => contradiction

private theorem uniqueSide {a b : Side} (same : a.bin = b.bin)
    (len : a.right.length = b.right.length) : a = b := by
  cases a
  cases b
  simp only [Side.bin,BinLedger.Bin.mk.injEq] at same
  obtain ⟨rfl,rfl,rfl,rfl,book⟩ := same
  have lengths := congrArg List.length book
  simp only [List.length_append,List.length_cons] at lengths
  dsimp only at len
  obtain ⟨rfl,tail⟩ := List.append_inj book (by omega)
  cases List.cons.inj tail
  congr

private theorem claim_slots {b q : Side} {u v : Nat} {x y : Side × Nat}
    (ok : collectPair b q u v = (x,y)) :
    x.1.right = b.right ∧ y.1.right = q.right := by
  unfold collectPair at ok
  dsimp only at ok
  split at ok <;> cases ok <;> exact ⟨rfl,rfl⟩

variable {claim : Pick c s actor raw .collect}

theorem Effect.fees (effect : Effect claim ops z) (initial : Ready c s) :
    ∃ x y, collectPair claim.base claim.quote c.cfg.baseTick c.cfg.quoteTick = (x,y) ∧
      ops = legs s.market s.market.vault actor x.2 y.2 ∧ Released claim x y z ∧
      c.cfg.baseTick ∣ x.2 ∧ c.cfg.quoteTick ∣ y.2 ∧
      collectPair x.1 y.1 c.cfg.baseTick c.cfg.quoteTick = ((x.1,0),(y.1,0)) ∧
      z.now.inventory claim.key true = x.1.bin ∧ z.now.inventory claim.key false = y.1.bin := by
  have safe := (LiquidityHistory.preserved (claim.history initial.2)).sound
  cases effect with
  | @collect x y after kind outputs order run =>
    have paid := Liquidity.collected (LiquidityHistory.backed safe claim.row) claim.outside.symm
      s.market.distinct c.cfg.basePositive c.cfg.quotePositive outputs
      (by rw [claim.previous]; rw [order] at run; exact run)
    rw [claim.previous] at paid
    obtain ⟨enough,base,quote,idle,_⟩ := paid
    exact ⟨x,y,outputs,order,enough,base,quote,idle,
      by simp [LiquidityHistory.posted,LiquidityHistory.store],
      by simp [LiquidityHistory.posted,LiquidityHistory.store]⟩
  | add kind | remove kind => contradiction

/-- Repeating a claim for this position with no intervening state edit
    produces no payment, even under a different grant or approval. -/
theorem Effect.no_repeat {who : Fin n} {v : State n} {again : Pick c z who raw .collect}
    {ys : List (Ledger.Op n)}
    (effect : Effect claim ops z) (initial : Ready c s) (second : Effect again ys v) : ys = [] := by
  obtain ⟨same,slot,_⟩ := claim.unique again
  obtain ⟨x,y,outputs,_,_,_,_,idle,base,quote⟩ := effect.fees initial
  obtain ⟨left,right⟩ := claim_slots outputs
  have current : again.state = z.now := by
    rcases again.staged with past | ⟨kind,_⟩
    · exact past
    · contradiction
  have b : again.base = x.1 := uniqueSide (by rw [← again.row.base,current,← same,base])
    (by rw [left,again.index,claim.index,slot])
  have q : again.quote = y.1 := uniqueSide (by rw [← again.row.quote,current,← same,quote])
    (by rw [right,← again.row.slot,← claim.row.slot,claim.index,again.index,slot])
  cases second with
  | collect _ pay order _ =>
    rw [b,q,idle] at pay
    cases pay
    exact order
  | add kind | remove kind => contradiction

end SoraSwap.LiquidityPosted
