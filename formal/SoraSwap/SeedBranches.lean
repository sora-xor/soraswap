/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetRoutes
import SoraSwap.SeedPosted

/-!
Recover the projected seed sites from a signed ticket and a payment count.
A successful seed stages and deposits both assets. Only the inventory
top-up and the release of surplus proceeds can add transfers. The product
check supplies the branch conditions absent from the path projection.
-/
namespace SoraSwap.SeedBranches
open SeedPosted
open AssetIntent (Ticket)
open AssetPath (Code Site Runs)
open PostedHistory (Policy Batch Approved)
open AuctionSettlement.Projection (leg)
open Ledger (Op)

variable {n : Nat} {c : Manager n} {s v : State n} {actor : Fin n} {d : Policy n}
  {t : Ticket} {r : Route} {i : Action} {b : Batch n} {ops : List (Op n)}
  {next : Ledger.State n → State n} {now q z : Nat}

def body : Route → Code
  | .executor => AssetRoutes.«launchpad.liquidity_executor.seed_liquidity»
  | .seed => AssetRoutes.«launchpad.sale_factory.seed_liquidity»
  | .finalize => AssetRoutes.«launchpad.sale_factory.finalize_sale_activation»

def deposit (tail : List String) (name : String) : Site :=
  ⟨name :: "dlmm.dlmm_pool.transfer_pair#0" ::
    "dlmm.dlmm_pool.add_position_liquidity_impl#0" ::
    "dlmm.dlmm_pool.seed_launchpad_liquidity#2" :: tail,0,.transfer⟩

def core (tail : List String) : List Site :=
  [⟨"launchpad.liquidity_executor.move_seed#0" :: tail,0,.transfer⟩,
   ⟨"launchpad.liquidity_executor.move_seed#1" :: tail,0,.transfer⟩,
   deposit tail "dlmm.dlmm_pool.move_asset_if_needed#0",
   deposit tail "dlmm.dlmm_pool.move_asset_if_needed#1"]

def word (r : Route) (claim proceeds : Bool) : List Site :=
  if r = .executor then core [r.name] else
    let call := if r = .seed then "launchpad.sale_factory.activate_seed#0"
                else "launchpad.sale_factory.activate_seed#1"
    let top : Site := ⟨["launchpad.sale_factory.move_asset_if_needed#0",r.name],0,.transfer⟩
    let pay : Site := ⟨["launchpad.sale_factory.move_asset_if_needed#1",call,r.name],0,.transfer⟩
    (if r = .finalize ∧ claim then [top] else []) ++
      core ["launchpad.liquidity_executor.seed_liquidity#0",call,r.name] ++
      (if proceeds then [pay] else [])

theorem projected (r : Route) (claim proceeds : Bool) :
    Runs r.name (body r) (word r claim proceeds) := by
  apply (AssetPath.exact_sites ..).mp
  cases r <;> cases claim <;> cases proceeds <;> decide +kernel

def topUp (t : Ticket) : Route → Option Nat
  | .finalize => quantity t "claim_inventory_amount"
  | _ => some 0

def recover (t : Ticket) (width : Nat) : Option (List Site) := do
  let r ← route t.signature.root
  let q ← topUp t r
  let fixed := if q > 0 then 5 else 4
  guard (width = fixed ∨ (r ≠ .executor ∧ width = fixed + 1))
  return word r (decide (q > 0)) (decide (width > fixed))

def transfers (c : Manager n) (u w : Nat) : List (Op n) :=
  [⟨c.base,.transfer c.factory.account c.executor u⟩,
   ⟨c.quote,.transfer c.factory.account c.executor w⟩,
   ⟨c.base,.transfer c.executor c.vault u⟩,
   ⟨c.quote,.transfer c.executor c.vault w⟩]

def Exact (t : Ticket) (r : Route) (width q z : Nat) : Prop :=
  let sites := word r (decide (q > 0)) (decide (z > 0))
  t.signature.root = r.name ∧ topUp t r = some q ∧
  (width = 4 ↔ q = 0 ∧ z = 0) ∧
  (width = 5 ↔ (0 < q ∧ z = 0) ∨ (q = 0 ∧ 0 < z)) ∧
  (width = 6 ↔ 0 < q ∧ 0 < z) ∧
  recover t width = some sites ∧ sites.length = width ∧ Runs r.name (body r) sites

theorem decoded (root : t.signature.root = r.name) (read : topUp t r = some q)
    (direct : r = .executor → z = 0) :
    Exact t r (4 + (if q > 0 then 1 else 0) + (if z > 0 then 1 else 0)) q z := by
  refine ⟨root,read,by grind,by grind,by grind,?_,?_,projected ..⟩
  · simp only [recover,root,named,Option.bind_eq_bind,Option.bind_some,read]
    by_cases h : q > 0 <;> by_cases g : z > 0
    all_goals simp [h,g,guard] <;> grind
  cases r <;> simp [topUp] at read direct
  all_goals try subst q
  all_goals try subst z
  all_goals simp [word,core] <;> grind

def Describes (c : Manager n) (s : State n) (actor : Fin n) (t : Ticket)
    (r : Route) (ops : List (Op n)) : Action → Prop
  | .direct u w =>
    r = .executor ∧ actor = c.factory.account ∧ 0 < u ∧ 0 < w ∧
    ops = transfers c u w ∧ Exact t r ops.length 0 0
  | .sale id claim =>
    r = (if claim.isSome then .finalize else .seed) ∧
    ∃ u w z, c.plans id = some (u,w) ∧ 0 < u ∧ 0 < w ∧
      z + u = (s.sales.sale id).raised ∧
      ops = leg actor c.factory.account c.quote (claim.getD 0) ++ transfers c u w ++
        leg c.factory.account (c.factory.terms id).treasury c.base z ∧
      Exact t r ops.length (claim.getD 0) z

theorem saleRead {id : Nat} {claim : Option Nat}
    (input : read c t r = some (.sale id claim)) :
    r = (if claim.isSome then .finalize else .seed) ∧ topUp t r = some (claim.getD 0) := by
  cases r <;> simp [SeedPosted.read,topUp,Option.bind_eq_some_iff] at input ⊢ <;> grind

theorem transition (initial : Ready c s) (root : t.signature.root = r.name)
    (input : read c t r = some i) (step : Transition c s actor now i (next,ops)) :
    Describes c s actor t r ops i := by
  cases step with
  | @direct u w _ who _ enabled _ =>
    have routeEq : r = .executor := by
      cases r <;> simp [SeedPosted.read,Option.bind_eq_some_iff] at input ⊢
    subst r
    simp only [Liquidity.Projection.route,order,ite_true,decide_eq_true_eq] at enabled
    obtain ⟨_,_,_,base,quote,_⟩ := enabled
    have equal : stagePair c u w ++ depositPair c u w = transfers c u w := by
      simp [transfers,stagePair,depositPair,Liquidity.Projection.pair,leg,base,quote]
    refine ⟨rfl,who,base,quote,equal,?_⟩
    rw [equal]
    exact decoded (q := 0) (z := 0) root rfl (fun _ => rfl)
  | @sale id claim u w b _ _ plan before permitted _ =>
    obtain ⟨method,claimRead⟩ := saleRead input
    obtain ⟨_,_,_,base,quote,covered,_⟩ := admitted permitted
    obtain ⟨_,_,_,raised,_⟩ := staged initial before
    obtain ⟨_,pay,token,_⟩ := SaleActivation.guards permitted
    rw [extra_eq] at covered
    let z := (b.sale id).raised - u
    have proceeds : z + u = (s.sales.sale id).raised :=
      (Nat.sub_add_cancel covered).trans raised
    have equal : journal c id actor (claim.getD 0) ((extra b id (claim.getD 0)).sale id)
        (order c u w) =
        leg actor c.factory.account c.quote (claim.getD 0) ++ transfers c u w ++
          leg c.factory.account (c.factory.terms id).treasury c.base z := by
      simp [journal,refill,stagePair,depositPair,Liquidity.Projection.pair,leg,
        transfers,pay,token,path,SaleActivation.Projection.proceeds,order,extra_eq,z,base,quote]
    refine ⟨method,u,w,z,plan,base,quote,proceeds,equal,?_⟩
    have other : r ≠ .executor := by rw [method]; split <;> decide
    rw [equal,List.length_append,List.length_append]
    have hit := decoded (z := z) root claimRead (fun h => (other h).elim)
    simpa [leg,transfers,Nat.add_comm 4,apply_ite List.length] using hit

theorem posted (initial : Ready c s) (ok : step d c s b = some v) :
    ∃ a r actor i, Approved d b a ∧ route b.name = some r ∧
      d.resolve.account (d.users a.ticket.key).account = some actor ∧
      read c a.ticket r = some i ∧ Describes c s actor a.ticket r b.ops i := by
  obtain ⟨a,look,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨r,path,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actor,who,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨i,input,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨choice,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i guard
    obtain ⟨_,_,_,_,_,ops,_⟩ := guard
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp look
    refine ⟨a,r,actor,i,PostedHistory.lookup_iff.mp look,path,who,input,?_⟩
    unfold route at path
    have chosen := List.find?_some path
    have named : b.name = r.name := (of_decide_eq_true chosen).symm
    rw [ops]
    exact transition initial (root.trans named) input choice.property
  contradiction

/-- Under the product invariants the decoder succeeds without reading
    the state, the payment contents or a caller-supplied branch. -/
theorem recovery (initial : Ready c s) (ok : step d c s b = some v) :
    ∃ a r q z, Approved d b a ∧ route b.name = some r ∧ Exact a.ticket r b.ops.length q z := by
  obtain ⟨a,r,_,i,issued,called,_,_,desc⟩ := posted initial ok
  cases i with
  | direct _ _ => exact ⟨a,r,0,0,issued,called,desc.2.2.2.2.2⟩
  | sale id claim =>
    obtain ⟨_,_,_,z,_,_,_,_,_,hit⟩ := desc
    exact ⟨a,r,claim.getD 0,z,issued,called,hit⟩

end SoraSwap.SeedBranches
