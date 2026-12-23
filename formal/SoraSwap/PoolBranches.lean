/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.BranchPlan

/-!
An accepted pool edit transfers the positive sides of a base/quote pair
in that order. Recover the projected sites from the root and the assets
alone. Equality with a reviewed word uses the generated bindings and a
resolver reading this pool's two distinct assets at the signed address.
-/
namespace SoraSwap.PoolBranches
open LiquidityPosted
open AssetIntent (Ticket)
open AssetPath (Code Site Runs Rule)
open AssetInstruction (Resolution)
open AssetAlignment (align alignFrom)
open PostedHistory (Policy Batch Approved)
open SwapHistory (Market)
open Ledger (Op)

variable {n : Nat} {m : Market n} {r : Route} {t : Ticket} {ρ : Resolution n}
  {ops : List (Op n)} {w : List Site} {c : Manager n} {s z : State n}
  {d : Policy n} {b : Batch n} {actor : Fin n} {raw : String} {change : Change}
  {p : Pick c s actor raw change}

def body : Route → Code
  | .add => AssetRoutes.«dlmm.dlmm_pool.add_position_liquidity»
  | .collect => AssetRoutes.«dlmm.dlmm_pool.collect_position_fees»
  | .remove => AssetRoutes.«dlmm.dlmm_pool.remove_position_liquidity»
  | .seed => AssetRoutes.«dlmm.dlmm_pool.seed_bin»
  | .launch => AssetRoutes.«dlmm.dlmm_pool.seed_launchpad_liquidity»

def site (r : Route) (base : Bool) : Site :=
  let caller := match r with
    | .remove | .collect => [r.name]
    | _ => ["dlmm.dlmm_pool.add_position_liquidity_impl#0",r.name]
  let label := if base then "dlmm.dlmm_pool.move_asset_if_needed#0"
               else "dlmm.dlmm_pool.move_asset_if_needed#1"
  ⟨label :: "dlmm.dlmm_pool.transfer_pair#0" :: caller,0,.transfer⟩

def word (r : Route) (x y : Nat) :=
  (if x > 0 then [site r true] else []) ++ (if y > 0 then [site r false] else [])

def key (base : Bool) := if base then "BaseAsset" else "QuoteAsset"

def scalar (r : Route) (base : Bool) :=
  ((AssetBinding.bind AssetBindings.all (site r base)).bind fun b =>
    AssetPrincipal.select r.signature b "asset_definition").any fun
      | .scalar f .asset => decide (f.expr = key base) &&
          f.before.all fun e => decide (AssetBindings.owners.lookup e.target = some "dlmm.dlmm_pool")
      | _ => false

theorem classified (r : Route) (base : Bool) : scalar r base = true := by
  cases r <;> cases base <;> decide +kernel

theorem paths (r : Route) (w : List Site) :
    Runs r.name (body r) w ↔ w = [] ∨ w = [site r true] ∨ w = [site r false] ∨
      w = [site r true, site r false] := by
  have all : SiteMachine.words r.name (body r) =
      if r = .collect then [[],[site r true,site r false],[site r true],[site r false]]
      else [[site r true,site r false],[site r true],[site r false],[]] := by
    cases r <;> decide +kernel
  rw [← SiteMachine.words_iff,all]
  split <;> simp <;> grind

theorem projected (r : Route) (x y : Nat) : Runs r.name (body r) (word r x y) := by
  apply (paths ..).mpr
  unfold word
  split <;> split <;> simp

def label (m : Market n) (r : Route) (o : Op n) :=
  if o.asset = m.asset true then some (site r true)
  else if o.asset = m.asset false then some (site r false) else none

/-- Decode only the asset order of an already checked batch. Validation
    of actions, destinations and quantities belongs to the product step. -/
def recover (m : Market n) (name : String) (ops : List (Op n)) : Option (List Site) := do
  let r ← route name
  let sites ← ops.mapM (label m r)
  guard (AssetPath.accepts id r.name (body r) sites)
  return sites

theorem recover_iff (name : String) :
    recover m name ops = some w ↔
      ∃ r, route name = some r ∧ ops.mapM (label m r) = some w ∧ Runs r.name (body r) w := by
  simp [recover,guard,Option.bind_eq_some_iff,← AssetPath.exact_sites]

theorem decode (m : Market n) (r : Route) (src dst : Fin n) (x y : Nat) :
    recover m r.name (legs m src dst x y) = some (word r x y) := by
  refine (recover_iff _).mpr ⟨r,named _,?_,projected ..⟩
  by_cases hx : x > 0 <;> by_cases hy : y > 0 <;>
    simp [legs,Liquidity.Projection.pair,AuctionSettlement.Projection.leg,word,label,hx,hy,m.distinct.symm]

def Linked (m : Market n) (ρ : Resolution n) (t : Ticket) :=
  t.contract = "dlmm.dlmm_pool" ∧
    ∀ side, ρ.storage.assetAt t.address (key side) = some (m.asset side)

theorem localCalls (ρ : Resolution n) (ctx : AssetFrame.Context) (cs : List AssetBinding.Call)
    (localOnly : ∀ e ∈ cs, AssetBindings.owners.lookup e.target = some "dlmm.dlmm_pool") :
    AssetFrame.follow ρ.storage ctx "dlmm.dlmm_pool" cs = some ctx := by
  induction cs with
  | nil => rfl
  | cons e es ih =>
    rw [AssetFrame.follow,localOnly e List.mem_cons_self]
    exact ih (fun e hit => localOnly e (List.mem_cons_of_mem _ hit))

theorem resolved {base : Bool} {o : Op n} {i : Nat} {b : AssetBinding.Binding}
    (linked : Linked m ρ t) (sig : t.signature = r.signature)
    (bound : AssetBinding.bind AssetBindings.all (site r base) = some b)
    (principal : AssetPrincipal.Bound ρ t b i o) : label m r o = some (site r base) := by
  obtain ⟨src,chosen,_,hit⟩ := principal "asset_definition" (.asset o.asset)
    List.mem_cons_self (by intro h; contradiction)
  have check := classified r base
  rw [sig] at chosen
  simp only [scalar,bound,Option.bind_some,chosen,Option.any_some] at check
  cases src <;> try contradiction
  case scalar f source _ =>
    cases source <;> try contradiction
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at check
    have same : o.asset = m.asset base := by
      simpa [AssetPrincipal.read,AssetState.read,AssetFrame.context,linked.1,
        localCalls ρ _ _ check.2,check.1,linked.2,AssetPrincipal.operand,eq_comm] using hit
    cases base <;> simp [label,same,m.distinct.symm]

theorem aligned (linked : Linked m ρ t) (sig : t.signature = r.signature)
    (run : Runs r.name (body r) w) (ok : align AssetBindings.all ρ t w ops = true) :
    recover m r.name ops = some w := by
  refine (recover_iff _).mpr ⟨r,named _,?_,run⟩
  have tags : ∀ s ∈ w, s = site r true ∨ s = site r false := by
    rcases (paths ..).mp run with rfl|rfl|rfl|rfl <;> simp
  have paired := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  clear ok run
  generalize (0 : Nat) = i at paired
  induction w generalizing i ops with
  | nil => cases ops <;> first | rfl | contradiction
  | cons s w ih =>
    cases ops with
    | nil => contradiction
    | cons o ops =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp paired
      rw [Option.any_eq_true] at first
      obtain ⟨b,bound,checks⟩ := first
      have principal := AssetPrincipal.check_iff.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).2
      have labelEq : label m r o = some s := by
        rcases tags s List.mem_cons_self with rfl|rfl <;> exact resolved linked sig bound principal
      have tail := ih (fun s mem => tags s (List.mem_cons_of_mem _ mem)) _ rest
      simp [labelEq,tail]

theorem unique {other : List Site} (linked : Linked m ρ t) (sig : t.signature = r.signature)
    (run : Runs r.name (body r) w) (ok : align AssetBindings.all ρ t w ops = true)
    (otherRun : Runs r.name (body r) other)
    (otherOk : align AssetBindings.all ρ t other ops = true) : w = other :=
  Option.some.inj ((aligned linked sig run ok).symm.trans (aligned linked sig otherRun otherOk))

theorem positive {a : Liquidity.Request} {rb rq supply : Nat} {out : Liquidity.Terms}
    (ok : Liquidity.Admitted a rb rq supply out) : 0 < a.base + a.quote := by
  have minted := ok.positive
  by_cases h : a.base = 0 ∧ a.quote = 0
  · rw [ok.exactTerms] at minted
    unfold Liquidity.Projection.terms at minted
    split at minted <;> simp [BinFees.value,h.1,h.2] at minted
  omega

def Exact (m : Market n) (r : Route) (src dst : Fin n) (x y : Nat) (ops : List (Op n)) :=
  ops = legs m src dst x y ∧
  (r ≠ .collect → 0 < x + y) ∧
  (r = .launch → 0 < x ∧ 0 < y) ∧
  recover m r.name ops = some (word r x y) ∧ Runs r.name (body r) (word r x y)

theorem omissions {src dst : Fin n} {x y : Nat} (ok : Exact m r src dst x y ops) :
    (ops = [] ↔ x = 0 ∧ y = 0) ∧
    (ops.length = 1 ↔ (0 < x ∧ y = 0) ∨ (x = 0 ∧ 0 < y)) ∧
    (ops.length = 2 ↔ 0 < x ∧ 0 < y) ∧
    (ops = [] → r = .collect) ∧ (r = .launch → ops.length = 2) := by
  obtain ⟨order,paid,both,_⟩ := ok
  rw [order]
  by_cases hx : x > 0 <;> by_cases hy : y > 0 <;>
    simp [legs,Liquidity.Projection.pair,AuctionSettlement.Projection.leg,hx,hy] <;> grind

def Describes (r : Route) (p : Pick c s actor raw change) (ops : List (Op n)) :=
  match (generalizing := false) change with
  | .add _ x y _ _ => Exact s.market r actor s.market.vault x y ops
  | .remove shares => ∃ x y,
      Liquidity.Projection.withdraw p.base p.quote shares c.cfg.baseTick c.cfg.quoteTick = some (x,y) ∧
      Exact s.market r s.market.vault actor x.2 y.2 ops
  | .collect =>
    let out := Liquidity.Projection.collectPair p.base p.quote c.cfg.baseTick c.cfg.quoteTick
    Exact s.market r s.market.vault actor out.1.2 out.2.2 ops

theorem described (initial : Ready c s) (input : read c t r = some (raw,change))
    (ok : Effect p ops z) : Describes r p ops := by
  have paid := BranchPlan.pair_exact ok
  have data := fields input
  cases change with
  | add bin x y minimum launch =>
    obtain ⟨_,_,enabled,_,_,_,price,terms,_,approvedPair,_⟩ := ok.deposit initial
    simp only [BranchPlan.pair,Option.some.injEq] at paid
    subst ops
    refine ⟨rfl,fun _ => positive approvedPair,?_,decode ..,projected ..⟩
    intro eq
    subst r
    cases launch with
    | false => contradiction
    | true =>
      obtain ⟨_,_,base,quote,_⟩ := enabled rfl
      exact ⟨base,quote⟩
  | remove shares =>
    obtain ⟨x,y,rounded,_,_,pos,_⟩ := ok.removal initial
    simp only [BranchPlan.pair,rounded,Option.bind_eq_bind,Option.bind_some] at paid
    subst ops
    refine ⟨x,y,rounded,rfl,fun _ => pos,?_,decode ..,projected ..⟩
    intro eq; subst r; contradiction
  | collect =>
    have method : r = .collect := by cases r <;> first | rfl | contradiction
    subst r
    simp only [BranchPlan.pair,Option.some.injEq] at paid
    subst ops
    exact ⟨rfl,fun h => (h rfl).elim,by intro h; contradiction,decode ..,projected ..⟩

theorem route_name {name : String} (method : route name = some r) : name = r.name := by
  have hit := List.find?_some method
  exact (of_decide_eq_true hit).symm

theorem posted (initial : Ready c s) (method : route b.name = some r)
    (ok : step d c s b = some z) :
    ∃ a actor raw change, Approved d b a ∧ a.ticket.address = c.pool.poolAddress ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      read c a.ticket r = some (raw,change) ∧
      ∃ p : Pick c s actor raw change, Effect p b.ops z ∧ Describes r p b.ops := by
  have root : b.name = r.name := route_name method
  have no : SwapIntent.route b.name = none := by rw [root]; cases r <;> decide +kernel
  simp only [step,no,Option.isSome_none,Bool.false_eq_true,ite_false] at ok
  obtain ⟨a,lookup,rest⟩ := Option.bind_eq_some_iff.mp ok
  simp only [method,Option.bind_eq_bind,Option.bind_some] at rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨raw,change⟩,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  dsimp only at rest
  split at rest
  · rename_i allowed
    obtain ⟨p,_,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨_,move⟩,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    exact ⟨a,actor,raw,change,PostedHistory.lookup_iff.mp lookup,allowed.1,who,input,
      p,move,described initial input move⟩
  contradiction

/-- The decoder also identifies the original approved site word, provided
    the review used the generated route and the pool's own asset identifiers. -/
theorem reviewed {table : List Rule} {sites : Ticket → List Site} {a : AssetPermit.Approval n}
    (method : route b.name = some r) (approved : Approved d b a)
    (linked : Linked m d.resolve a.ticket)
    (generated : ∀ rule ∈ table, rule.entry.name = r.name → rule.body = body r)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    recover m b.name b.ops = some (sites a.ticket) := by
  have root : b.name = r.name := route_name method
  obtain ⟨_,_,_,named,issued⟩ := approved
  obtain ⟨⟨rule,mem,entry,run⟩,ok⟩ := AssetAlignment.checked pass issued
  have sig := signature issued.valid.declared (named.trans root)
  have same : rule.entry.name = r.name := entry.trans (named.trans root)
  rw [generated rule mem same,same] at run
  rw [root]
  exact aligned linked sig run ok

theorem recovery {table : List Rule} {sites : Ticket → List Site}
    (initial : Ready c s) (method : route b.name = some r) (ok : step d c s b = some z)
    (generated : ∀ rule ∈ table, rule.entry.name = r.name → rule.body = body r)
    (pass : d.approvals.all (AssetAlignment.review d.network d.users AssetSignatures.all
      d.resolve table AssetBindings.all sites) = true) :
    ∃ a src dst x y, Approved d b a ∧ a.ticket.address = c.pool.poolAddress ∧
      Exact s.market r src dst x y b.ops ∧
      (Linked s.market d.resolve a.ticket → sites a.ticket = word r x y) := by
  obtain ⟨a,actor,raw,change,approved,address,_,_,p,_,desc⟩ := posted initial method ok
  have amounts : ∃ src dst x y, Exact s.market r src dst x y b.ops := by
    cases change with
    | add | collect => exact ⟨_,_,_,_,desc⟩
    | remove =>
      obtain ⟨_,_,_,result⟩ := desc
      exact ⟨_,_,_,_,result⟩
  obtain ⟨src,dst,x,y,exactPair⟩ := amounts
  refine ⟨a,src,dst,x,y,approved,address,exactPair,?_⟩
  intro linked
  have found := reviewed method approved linked generated pass
  rw [route_name method] at found
  exact Option.some.inj (found.symm.trans exactPair.2.2.2.1)

end SoraSwap.PoolBranches
