/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchDirect
import SoraSwap.BranchReplay
import SoraSwap.PathCensus

/-! The only additional inputs for the remaining committed writers are
    their product parameters and pre-call state. No payment lists or
    source sites are supplied to the dispatcher. -/
namespace SoraSwap.BranchFrame
open BranchDirect (direct)
open BranchPlan (Reader Matches)
open PostedHistory (Batch Policy lookup)
open SiteCandidates (Context candidates)
open RequestBook (Ticket)
open Ledger (Op)
open PathInventory (writers)

inductive Family where
  | auction | bridge | liquidity | seed | sale | options | market
  deriving DecidableEq

def routes : List (String × Family) :=
  [(AuctionPosted.Route.cancel.name,.auction),
   (AuctionPosted.Route.settle.name,.auction),
   (BridgePosted.Route.finalize.name,.bridge),
   (BridgePosted.Route.lock.name,.bridge),
   (LiquidityPosted.Route.add.name,.liquidity),
   (LiquidityPosted.Route.collect.name,.liquidity),
   (LiquidityPosted.Route.remove.name,.liquidity),
   (LiquidityPosted.Route.seed.name,.liquidity),
   (LiquidityPosted.Route.launch.name,.liquidity),
   (SeedPosted.Route.executor.name,.seed),
   (SalePosted.Route.create.name,.sale),
   (SeedPosted.Route.finalize.name,.seed),
   (SeedPosted.Route.seed.name,.seed),
   (OptionsPosted.Route.outperformance.name,.options),
   (OptionsPosted.Route.expired.name,.options),
   (PerpsPosted.Route.modify.name,.market),
   (PerpsPosted.Route.tick.name,.market),
   (PerpsPosted.Route.liquidate.name,.market)]

theorem coverage :
    (writers.filter fun p => !direct p.1).map Prod.fst = routes.map Prod.fst ∧
    (routes.map Prod.fst).Nodup ∧ routes.length = 18 := by decide +kernel

theorem classified {root : String} (writer : root ∈ writers.map Prod.fst) :
    direct root = false ↔ ∃ group, routes.lookup root = some group := by
  have mem : (∃ group, routes.lookup root = some group) ↔ root ∈ routes.map Prod.fst := by
    rw [← Option.isSome_iff_exists,List.lookup_isSome_iff,List.mem_map]
    simp only [beq_iff_eq,eq_comm (a := root)]
  rw [mem,← coverage.1]
  simp only [List.mem_map,List.mem_filter,Bool.not_eq_true'] at writer ⊢
  grind

variable {n : Nat}

/-- Options include the dimensions of the series and position tables. -/
inductive Frame (n : Nat) where
  | auction (c : AuctionPosted.Manager n) (s : AuctionPosted.State n)
  | bridge (c : BridgePosted.Manager n) (s : BridgePosted.State n)
  | liquidity (c : LiquidityPosted.Manager n) (s : LiquidityPosted.State n)
  | seed (c : SeedPosted.Manager n) (s : SeedPosted.State n)
  | sale (c : SalePosted.Manager n) (s : SalePosted.State n)
  | options {m p : Nat} (c : OptionsPosted.Manager n m p) (s : OptionsPosted.State n m p)
  | market (c : PerpsPosted.Manager n) (s : PerpsPosted.State n)

/-- Package the calculation and the independent product check for the
    same book. The payment function below uses only the calculation. -/
structure Program (n : Nat) where
  kind : Family
  Book : Type
  initial : Book
  run : Reader n Book
  post : Policy n → Book → Batch n → Option Book
  enabled : String → Bool
  matchesStep : Matches run post enabled

def program : Frame n → Program n
  | .auction c s => ⟨.auction,_,s,_,_,_,BranchPlan.auction_iff c⟩
  | .bridge c s => ⟨.bridge,_,s,_,_,_,BranchPlan.bridge_iff c⟩
  | .liquidity c s => ⟨.liquidity,_,s,_,_,_,BranchPlan.liquidity_iff c⟩
  | .seed c s => ⟨.seed,_,s,_,_,_,BranchPlan.seed_iff c⟩
  | .sale c s => ⟨.sale,_,s,_,_,_,BranchPlan.sale_iff c⟩
  | .options c s => ⟨.options,_,s,_,_,_,BranchPlan.options_iff c⟩
  | .market c s => ⟨.market,_,s,_,_,_,BranchPlan.market_iff c⟩

def quote (f : Frame n) (e : Context n) (k : Ticket) :=
  let p := program f
  (BranchReplay.select p.run e p.initial k).map Prod.fst

def Applied (f : Frame n) (d : Policy n) (b : Batch n) :=
  let p := program f
  ∃ z, p.post d p.initial b = some z

variable {f : Frame n} {d : Policy n} {b : Batch n} {k : Ticket}
  {e : Context n} {root : String} {ops : List (Op n)}

theorem enabled (method : routes.lookup root = some (program f).kind) :
    (program f).enabled root = true := by
  have inside : (root,(program f).kind) ∈ routes := by
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp method
    rw [eq]; simp
  cases f <;> try rfl
  simp only [routes,program,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,reduceCtorEq,
    and_true,and_false,or_false,false_or] at inside
  simp only [program]
  rcases inside with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem exact (method : routes.lookup b.name = some (program f).kind)
    (users : e.users = d.users) (resolve : e.resolve = d.resolve)
    {a : AssetPermit.Approval n} (approved : lookup d b = some a)
    (tag : b.tag = some k) :
    quote f e k = some b.ops ↔ Applied f d b ∧ b.ops ≠ [] ∧ b.ops ∈ candidates e k.1 k.2 := by
  let p := program f
  have same (z : p.Book) := BranchReplay.step_iff (u := p.initial) (v := z) p.matchesStep (enabled method) users resolve tag approved
  unfold quote Applied
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨xs,z⟩,ok,eq⟩
    change xs = b.ops at eq
    subst xs
    obtain ⟨paid,active,mem⟩ := (same z).mp ok
    exact ⟨⟨z,paid⟩,active,mem⟩
  rintro ⟨⟨z,paid⟩,active,mem⟩
  exact ⟨(b.ops,z),(same z).mpr ⟨paid,active,mem⟩,rfl⟩

end SoraSwap.BranchFrame
