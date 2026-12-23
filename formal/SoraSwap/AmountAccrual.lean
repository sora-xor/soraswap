/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountFormula
import SoraSwap.FarmCustody
import SoraSwap.Markets
import SoraSwap.Launchpad

/-!
Quantities read after farm accrual, at liquidation and at a sale claim.
Use the contract's raw map cells, asset scale and height. The caller
checks the contract context and positivity of a posted transfer.
-/
namespace SoraSwap.AmountAccrual
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetValues (Value)
open AmountFormula (Inputs stock number whole)
open Markets.Margin (S seize)

inductive Rule where
  | farm
  | margin
  | vesting
  deriving DecidableEq

def classify (f : Frame) : Option Rule :=
  match f.before,f.name,f.expr with
  | [],"farms.farm.claim","reward" => some .farm
  | [],"margin.portfolio_margin.liquidate_account","seized" => some .margin
  | [],"launchpad.sale_factory.claim_allocation","amount" => some .vesting
  | _,_,_ => none

def select (b : Binding) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b "amount"
  return (f,← classify f)

def tick (s : Inputs) : Nat := 10 ^ (28 - s.scale)

def asName : Option Value → Option String
  | some (.name id) => some id
  | _ => none

def lookup (s : Inputs) (state id fallback : String) : Option String := do
  let hit ← s.cell state (.name id)
  asName (some (hit.getD (.name fallback)))

/-- Penalty basis points are fixed-point decimals, including the
    default 500 and the maximum 2000 permitted by the setter. -/
def penalty (s : Inputs) (market : String) : Option Nat := do
  let entry ← s.cell "MarketLiquidationPenaltyBps" (.name market)
  let .decimal z := entry.getD (.decimal (500 * S)) | none
  if 0 ≤ z ∧ z.toNat ≤ 2000 * S then some z.toNat else none

def reward (s : Inputs) : Option Nat := do
  let id ← asName (s.arg "position")
  let accrued ← stock s (.name id) "Accrued"
  return Pricing.down accrued 1 (tick s)

def seizure (s : Inputs) : Option Nat := do
  let id ← asName (s.arg "account_key")
  let market ← lookup s "AccountMarket" id id
  let collateral ← stock s (.name id) "AccountCollateral"
  let exposure ← stock s (.name id) "AccountExposure"
  let rate ← penalty s market
  if tick s ∣ collateral then return seize collateral exposure rate (tick s)
  else none

def release (s : Inputs) : Option Nat := do
  let id ← asName (s.arg "allocation")
  let sale ← lookup s "AllocationSale" id "missing"
  let total ← stock s (.name id) "AllocationSaleAmount"
  let start ← number s (.name sale) "ClaimStartSlot"
  let finish ← number s (.name sale) "ClaimEndSlot"
  let now ← whole (s.scalar "context::block_height()")
  let claimed ← stock s (.name id) "AllocationClaimed"
  let target := Launchpad.vested total start finish now (tick s)
  if start < finish ∧ tick s ∣ total ∧ tick s ∣ claimed ∧ claimed < target then
    some (target - claimed)
  else none

def compute (s : Inputs) (r : Rule) : Option Nat :=
  if s.scale ≤ 28 then
    match r with
    | .farm => reward s
    | .margin => seizure s
    | .vesting => release s
  else none

variable {s : Inputs} {id : String} {q : Nat} {b : Binding} {f : Frame} {r : Rule}

theorem selected (hit : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧ classify f = some r := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,pos,_,choice,eq⟩ := hit
  cases eq
  exact ⟨pos,choice⟩

theorem positive (s : Inputs) : 0 < tick s := by
  exact Nat.pow_pos (by decide)

theorem scale (ok : compute s r = some q) : s.scale ≤ 28 := by
  unfold compute at ok
  split at ok
  · assumption
  · contradiction

theorem name_iff {v : Option Value} : asName v = some id ↔ v = some (.name id) := by
  cases v with
  | none => simp [asName]
  | some val => cases val <;> simp [asName]

theorem lookup_iff {state key fallback : String} :
    lookup s state key fallback = some id ↔
      s.cell state (.name key) = some (some (.name id)) ∨
      (s.cell state (.name key) = some none ∧ id = fallback) := by
  unfold lookup
  cases s.cell state (.name key) with
  | none => simp
  | some entry => cases entry <;> simp [name_iff,eq_comm (a := id)]

theorem penalty_iff :
    penalty s id = some q ↔ q ≤ 2000 * S ∧
      (s.cell "MarketLiquidationPenaltyBps" (.name id) = some (some (.decimal q)) ∨
       (s.cell "MarketLiquidationPenaltyBps" (.name id) = some none ∧ q = 500 * S)) := by
  unfold penalty
  cases s.cell "MarketLiquidationPenaltyBps" (.name id) with
  | none => simp
  | some entry =>
    cases entry with
    | none =>
      simp [eq_comm (a := q),S]
      omega
    | some val =>
      cases val <;> simp
      unfold S
      omega

theorem farm_amount (ok : compute s .farm = some q) :
    ∃ id accrued, s.arg "position" = some (.name id) ∧
      stock s (.name id) "Accrued" = some accrued ∧ q = Pricing.down accrued 1 (tick s) ∧
      q ≤ accrued ∧ accrued < q + tick s ∧ tick s ∣ q := by
  have boundScale := scale ok
  rw [compute,ite_eq_left boundScale] at ok
  obtain ⟨id,field,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨accrued,row,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  refine ⟨id,accrued,name_iff.mp field,row,rfl,?_⟩
  simpa only [Nat.mul_one] using Pricing.floor_spec accrued 1 _ (by decide) (positive s)

theorem farm_reward {n : Nat} (v : FarmCustody.Venue n) (p : Staking.Farm.Position)
    (ok : compute s .farm = some q) (field : s.arg "position" = some (.name id))
    (row : stock s (.name id) "Accrued" = some p.accrued) (same : tick s = v.tick) :
    q = FarmCustody.reward v p := by
  obtain ⟨key,accrued,h,seen,eq,_⟩ := farm_amount ok
  rw [field] at h
  cases h
  rw [row] at seen
  cases seen
  rw [eq,same]
  rfl

theorem margin_amount (ok : compute s .margin = some q) :
    ∃ id market collateral exposure rate,
      s.arg "account_key" = some (.name id) ∧ lookup s "AccountMarket" id id = some market ∧
      stock s (.name id) "AccountCollateral" = some collateral ∧
      stock s (.name id) "AccountExposure" = some exposure ∧ penalty s market = some rate ∧
      q = seize collateral exposure rate (tick s) ∧ q ≤ collateral ∧
      collateral - q + q = collateral ∧ tick s ∣ q ∧ tick s ∣ collateral - q ∧
      q * (10000 * S) ≤ exposure * (10000 * S + rate) := by
  have boundScale := scale ok
  rw [compute,ite_eq_left boundScale] at ok
  change seizure s = some q at ok
  simp only [seizure,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨id,arg,market,mkt,c,held,x,risk,rate,seen,eq⟩ := ok
  split at eq
  · cases eq
    exact ⟨id,market,c,x,rate,name_iff.mp arg,mkt,held,risk,seen,rfl,
      Markets.Margin.liquidation c x rate _ ‹_› (positive s)⟩
  · contradiction

theorem vesting_amount (ok : compute s .vesting = some q) :
    ∃ id sale total start finish now claimed,
      s.arg "allocation" = some (.name id) ∧ lookup s "AllocationSale" id "missing" = some sale ∧
      stock s (.name id) "AllocationSaleAmount" = some total ∧
      number s (.name sale) "ClaimStartSlot" = some start ∧
      number s (.name sale) "ClaimEndSlot" = some finish ∧
      whole (s.scalar "context::block_height()") = some now ∧
      stock s (.name id) "AllocationClaimed" = some claimed ∧ start < finish ∧
      claimed + q = Launchpad.vested total start finish now (tick s) ∧
      0 < q ∧ tick s ∣ q ∧ claimed + q ≤ total ∧
      (finish ≤ now → claimed + q = total) := by
  have boundScale := scale ok
  rw [compute,ite_eq_left boundScale] at ok
  change release s = some q at ok
  simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨id,arg,sale,linked,total,bought,start,left,finish,right,now,height,claimed,paid,eq⟩ := ok
  split at eq
  · rename_i ready
    cases eq
    obtain ⟨window,grid,previous,more⟩ := ready
    obtain ⟨bound,aligned,done,_⟩ := Launchpad.vesting (now := now) window (positive s) grid
    have sum := Nat.add_sub_of_le (Nat.le_of_lt more)
    exact ⟨id,sale,total,start,finish,now,claimed,name_iff.mp arg,linked,bought,left,right,
      height,paid,window,sum,Nat.sub_pos_of_lt more,Nat.dvd_sub aligned previous,
      by rw [sum]; exact bound,fun closed => sum.trans (done closed)⟩
  · contradiction

end SoraSwap.AmountAccrual
