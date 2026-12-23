/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyBook
import SoraSwap.LiquidityPosted

/-!
Read the cash terms of a request without consulting any dynamic pool
snapshot. The generic pool swap allows a partial fill. The launchpad
method supplies *both* assets despite its second argument's name.
-/
namespace SoraSwap.DlmmTerms
open LiquidityPosted (Manager Change)
open WriterBody (Input input)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open SwapIntent (Venue Quote Route)
open PostedHistory (Policy)

inductive Terms where
  | swap (side : Bool) (amount minimum : Nat) (full : Bool)
  | deposit (base quote : Nat)
  | payout
  deriving DecidableEq

def Terms.cap (terms : Terms) (side : Bool) : Nat :=
  match terms with
  | .swap base x _ _ => if side = base then x else 0
  | .deposit x y => if side then x else y
  | .payout => 0

def Terms.floor (terms : Terms) (side : Bool) : Nat :=
  match terms with
  | .swap base _ m _ => if side = base then 0 else m
  | _ => 0

variable {n : Nat} {c : Manager n} {d : Policy n} {t : Ticket} {v : Venue n} {q : Quote n}
  {r : Route} {u : LiquidityPosted.Route} {raw : String} {change : Change}

def qty (i : Input) (name : String) := (i.args.lookup name).bind AssetNumber.quantity

def side (ρ : Resolution n) (asset : Bool → Ledger.Asset) (i : Input) : Route → Option Bool
  | .pool => do
    let a ← (i.args.lookup "input_asset").bind ρ.asset
    if a = asset true then some true else if a = asset false then some false else none
  | .router => do
    let flag ← i.args.lookup "input_is_base"
    if flag = "1" then some true else if flag = "0" then some false else none
  | .poolBase | .routerBase => some true
  | .poolQuote | .routerQuote => some false

def terms (ρ : Resolution n) (c : Manager n) (i : Input) : Option Terms := do
  match SwapIntent.route i.signature.root with
  | some swap =>
    if i.address = (if swap.via then c.pool.routerAddress else c.pool.poolAddress) then
      return .swap (← side ρ c.pool.market.asset i swap) (← qty i "amount_in")
        (← qty i "min_out") swap.full
    else none
  | none =>
    if i.address = c.pool.poolAddress then
      match ← LiquidityPosted.route i.signature.root with
      | .add | .seed => return .deposit (← qty i "base_amount") (← qty i "quote_amount")
      | .launch => return .deposit (← qty i "amount_in") (← qty i "min_out")
      | .remove | .collect => return .payout
    else none

def decode (d : Policy n) (c : Manager n) (wallet : Fin n) (b : BodyBook.Body) : Option Terms := do
  if d.resolve.account (d.users b.1).account = some wallet then
    terms d.resolve c (← WriterBody.decode d.users b.1 b.2)
  else none

def edit : Change → Terms
  | .add _ x y _ _ => .deposit x y
  | _ => .payout

theorem liquidity (name : t.signature.root = u.name) (addr : t.address = c.pool.poolAddress)
    (parsed : LiquidityPosted.read c t u = some (raw,change)) :
    terms d.resolve c (input t) = some (edit change) := by
  have no : SwapIntent.route u.name = none := by cases u <;> decide +kernel
  simp only [terms,input,name,addr,no,LiquidityPosted.named,ite_true,Option.bind_eq_bind,Option.bind_some]
  cases u <;> simp only [LiquidityPosted.read,Option.bind_eq_bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq,Prod.mk.injEq] at parsed
  · obtain ⟨_,_,_,_,x,hx,y,hy,m,_,_,rfl⟩ := parsed
    simp only [qty,LiquidityPosted.quantity] at hx hy ⊢
    rw [hx]; simp only [Option.bind_some,hy]; rfl
  · obtain ⟨_,_,_,rfl⟩ := parsed
    rfl
  · obtain ⟨_,_,_,_,_,rfl⟩ := parsed
    rfl
  · obtain ⟨_,_,_,_,x,hx,y,hy,_,rfl⟩ := parsed
    simp only [qty,LiquidityPosted.quantity] at hx hy ⊢
    rw [hx]; simp only [Option.bind_some,hy]; rfl
  · obtain ⟨x,hx,y,hy,_,rfl⟩ := parsed
    simp only [qty,LiquidityPosted.quantity] at hx hy ⊢
    rw [hx]; simp only [Option.bind_some,hy]; rfl

theorem direction (asset : v.asset = c.pool.market.asset)
    (right : SwapIntent.direction v d.resolve t r = true) :
    side d.resolve c.pool.market.asset (input t) r = some v.base := by
  rw [← asset]
  cases r with
  | pool =>
    have hit := of_decide_eq_true right
    simp only [side,input,hit,Option.bind_eq_bind,Option.bind_some,Venue.input]
    cases v.base <;> simp [v.distinct.symm]
  | router =>
    have hit := of_decide_eq_true right
    simp only [side,input,hit,Option.bind_eq_bind,Option.bind_some]
    cases v.base <;> decide
  | poolBase | routerBase => exact congrArg some right.symm
  | poolQuote | routerQuote =>
    simp only [SwapIntent.direction,Bool.not_eq_true'] at right
    exact congrArg some right.symm

theorem trade (name : t.signature.root = r.name)
    (addr : t.address = (if r.via then c.pool.routerAddress else c.pool.poolAddress))
    (asset : v.asset = c.pool.market.asset)
    (priced : SwapIntent.price v r d.users d.resolve t = some q) :
    terms d.resolve c (input t) = some (.swap v.base q.amount q.minimum r.full) := by
  have dir := direction (d := d) asset (SwapIntent.priced priced).side
  unfold SwapIntent.price at priced
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp priced
  split at rest
  · obtain ⟨a,h,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨m,hm,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [terms,input,name,addr,SwapIntent.named,ite_true,qty,Option.bind_eq_bind,
      Option.bind_some,h,hm] at dir ⊢
    rw [dir]; rfl
  contradiction

end SoraSwap.DlmmTerms
