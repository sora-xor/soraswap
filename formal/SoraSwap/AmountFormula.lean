/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountRead
import SoraSwap.LedgerScale
import SoraSwap.Pricing

/-! Source expressions evaluated at the originating call frame. A missing
    observation differs from an observed empty map entry. -/
namespace SoraSwap.AmountFormula
open AssetBinding (Binding)
open AssetFrame (Frame)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetValues (Value)
open AssetOperands (trace)
open MapRead (argument)

inductive Rule where
  | listing
  | deposit (field : String)
  | settle
  | surplus
  | inventory
  | solver (fee : Bool)
  | premium
  deriving DecidableEq

def collateral (f : Frame) : Option Rule := do
  let source ← f.before.dropLast.getLast?
  if source.target = "perps.perps_engine.collect_collateral" then
    let k ← trace f.before "amount"
    if k ∈ ["amount","margin","margin_delta"] then return .deposit k
  if source.target = "perps.perps_engine.settle_collateral" ∧
     (f.before.getLast?.bind fun c => c.args.lookup "amount") = some "settled" ∧
     trace f.before.dropLast "amount" = some "amount" then return .settle
  none

def classify (f : Frame) : Option Rule :=
  match f.name,f.expr with
  | "bridge.sccp_bridge.charge_listing_fee","ListingFeeAmount" => some .listing
  | "perps.perps_engine.move_asset_if_needed","checked_quantity(amount)" => collateral f
  | "launchpad.sale_factory.create_token_sale","initial_supply-claim_inventory-seed_inventory" =>
      some .surplus
  | "launchpad.sale_factory.withdraw_inventory","amount" => some .inventory
  | "intents.settlement_router.fill_intent","solver_input" => some (.solver false)
  | "intents.settlement_router.fill_intent","fee" => some (.solver true)
  | "options.factory.buy_position","premium" =>
    if trace f.before "notional" = some "notional" ∧
       trace f.before "series_id" = some "series_id" then some .premium else none
  | _,_ => none

def select (b : Binding) : Option (Frame × Rule) := do
  let f ← AssetFrame.locate b "amount"
  return (f,← classify f)

structure Inputs where
  arg : String → Option Value
  scalar : String → Option Value
  cell : String → Value → Option (Option Value)
  scale : Nat

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {f : Frame} {r : Rule}
  {b : Binding} {a : Ledger.Asset} {i q : Nat}

def inputs (ρ : Resolution n) (t : Ticket) (i : Nat) (a : Ledger.Asset) : Inputs :=
  ⟨argument t, fun label => ρ.storage.observed t t.address label i,
    fun name k => ρ.storage.amountAt t t.address name k i, ρ.storage.scale a⟩

def qty : Option Value → Option Nat
  | some (.quantity x) => some x
  | _ => none

def whole : Option Value → Option Nat
  | some (.integer x) => if 0 ≤ x then some x.toNat else none
  | _ => none

def number (s : Inputs) (k : Value) (name : String) : Option Nat := do
  let x ← s.cell name k
  whole (some (x.getD (.integer 0)))

def stock (s : Inputs) (k : Value) (name : String) : Option Nat := do
  let x ← s.cell name k
  qty (some (x.getD (.quantity 0)))

def reserve (s : Inputs) (k : Value) : Option Nat := do
  let seeded ← number s k "Seeded"
  if seeded = 1 then do
      let sold ← stock s k "Sold"
      let claimed ← stock s k "ClaimedSupply"
      if claimed ≤ sold then some (sold - claimed) else none
  else some 0

def inventory (s : Inputs) (k : Value) : Option Nat := do
  let reserved ← reserve s k
  let claims ← stock s k "ClaimInventory"
  let seeds ← stock s k "SeedInventory"
  if reserved ≤ claims then some (claims - reserved + seeds) else none

def charge (x b tick : Nat) := Pricing.down (x * b) 10000 tick

def solver (x b scale : Nat) (fee : Bool) : Option Nat :=
  let tick := 10 ^ (28 - scale)
  if scale ≤ 28 ∧ b ≤ 10000 ∧ tick ∣ x then
    let cost := charge x b tick
    some (if fee then cost else x - cost)
  else none

def premium (x b bump scale : Nat) : Option Nat :=
  if scale ≤ 28 ∧ b ≤ 10000 ∧ bump ≤ 10000 then
    let tick := 10 ^ (28 - scale)
    let base := charge x b tick
    some (base + charge base bump tick)
  else none

def compute (s : Inputs) : Rule → Option Nat
  | .listing => qty (s.scalar "ListingFeeAmount")
  | .deposit k => do return (← whole (s.arg k)) * 10^28
  | .settle => do
    let x ← whole (s.arg "amount")
    let available ← whole (s.scalar "PerpsCollateralPoolBalance")
    if x ≤ available then some (x * 10^28) else none
  | .surplus => do
    let initial ← qty (s.arg "initial_supply")
    let claims ← qty (s.arg "claim_inventory")
    let seeds ← qty (s.arg "seed_inventory")
    if claims + seeds ≤ initial then some (initial - claims - seeds) else none
  | .inventory => do
    let some (.name sale) := s.arg "sale" | none
    inventory s (.name sale)
  | .solver fee => do
    let some (.name id) := s.arg "intent_id" | none
    solver (← stock s (.name id) "IntentAmountIn")
      (← number s (.name id) "IntentSolverFeeBps") s.scale fee
  | .premium => do
    let some (.integer id) := s.arg "series_id" | none
    let rate := number s (.integer id)
    let x ← qty (s.arg "notional")
    let b ← rate "OptFactorySeriesPremiumBps"
    let active ← rate "OptFactorySeriesBumpActive"
    let bump ← if active = 1 then rate "OptFactorySeriesBumpPercentBps" else some 0
    premium x b bump s.scale

def evaluate (ρ : Resolution n) (t : Ticket) (f : Frame) (r : Rule) (i : Nat)
    (a : Ledger.Asset) : Option Nat :=
  if f.owner = t.contract ∧ AssetFrame.context ρ t f = some ⟨t.address,none⟩ then do
    let x ← compute (inputs ρ t i a) r
    if 0 < x then some x else none
  else none

theorem selected (hit : select b = some (f,r)) :
    AssetFrame.locate b "amount" = some f ∧ classify f = some r := by
  simp only [select,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
  obtain ⟨_,pos,_,choice,eq⟩ := hit
  cases eq
  exact ⟨pos,choice⟩

theorem evaluated (ok : evaluate ρ t f r i a = some q) :
    f.owner = t.contract ∧
    AssetFrame.Route ρ.storage ⟨t.address,none⟩ t.contract f.before ⟨t.address,none⟩ ∧
    compute (inputs ρ t i a) r = some q ∧ 0 < q := by
  unfold evaluate at ok
  split at ok
  · rename_i ctx
    obtain ⟨x,read,out⟩ := Option.bind_eq_some_iff.mp ok
    split at out <;> cases out
    exact ⟨ctx.1,AssetFrame.follow_iff.mp ctx.2,read,‹_›⟩
  · contradiction

theorem evaluate_congr (scale : ρ.storage.scale a = τ.storage.scale a)
    (cells : ∀ state key, ρ.storage.amountAt t t.address state key i =
      τ.storage.amountAt t t.address state key i)
    (observations : ∀ label, ρ.storage.observed t t.address label i =
      τ.storage.observed t t.address label i) :
    evaluate ρ t f r i a = evaluate τ t f r i a := by
  have same : inputs ρ t i a = inputs τ t i a := by simp only [inputs,cells,observations,scale]
  simp only [evaluate,AmountRead.context_iff (ρ := ρ) (τ := τ),same]

end SoraSwap.AmountFormula
