/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetState

/-! Recover direction-dependent asset definitions. The pool takes a
    literal direction from each specialized entrypoint. Its general
    entrypoint checks membership of the signed input asset in the pair.
    TWAMM refunds and claims read direction by the forwarded order ID. -/
namespace SoraSwap.AssetChoice
open AssetFrame (Frame address locate)
open AssetBinding (Binding)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetOperands (trace)

inductive Direction where
  | fixed (base : Bool)
  | input (name : String)
  | hook
  | stored (name : String)
  | auction
  deriving DecidableEq, Repr

structure Choice where
  direction : Direction
  base : String
  quote : String
  output : Bool
  deriving DecidableEq, Repr

def pool (f : Frame) : Option Direction := do
  let edge ← f.before.getLast?
  match ← edge.args.lookup "base_input" with
  | "1" => some (.fixed true)
  | "0" => some (.fixed false)
  | "base_input" =>
    let outer := f.before.dropLast
    let caller ← outer.getLast?
    guard (caller.target = "dlmm.dlmm_pool.swap_exact_in_impl")
    return .input (← trace outer "input_asset")
  | _ => none

def classify (f : Frame) : Option Choice := do
  match f.name,f.expr with
  | "dlmm.dlmm_pool.swap_direction","input_asset"
  | "dlmm.dlmm_pool.swap_direction","output_asset" =>
    return ⟨← pool f,"BaseAsset","QuoteAsset",f.expr == "output_asset"⟩
  | "dlmm_hooks.hook_manager.schedule_twamm","input_asset(input_is_base:input_is_base)" =>
    return ⟨.hook,"HookManagerBaseAsset","HookManagerQuoteAsset",false⟩
  | "dlmm_hooks.hook_manager.close_twamm_order",
      "input_asset(input_is_base:TwammOrderInputIsBase.get(order_id).unwrap_or(0))"
  | "dlmm_hooks.hook_manager.claim_twamm",
      "output_asset(input_is_base:TwammOrderInputIsBase.get(order_id).unwrap_or(0))" =>
    return ⟨.stored (← trace f.before "order_id"),"HookManagerBaseAsset","HookManagerQuoteAsset",
      f.name == "dlmm_hooks.hook_manager.claim_twamm"⟩
  | "batch_amm.epoch_auction.submit_order","asset" =>
    return ⟨.auction,"AuctionBaseAsset","AuctionQuoteAsset",false⟩
  | _,_ => none

def select (b : Binding) (slot : String) : Option (Frame × Choice) := do
  let f ← locate b slot
  return (f,← classify f)

def signed (t : Ticket) (name : String) (kind : AssetABI.Kind) : Option String := do
  if (⟨name,kind⟩ : AssetABI.Param) ∈ t.signature.params then t.args.lookup name else none

def flag : Int → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

variable {n : Nat}

def inputBase (ρ : Resolution n) (t : Ticket) (addr : String) (a b : Ledger.Asset) :
    Direction → Option Bool
  | .fixed side => some side
  | .input name => do
    let coin ← ρ.asset (← signed t name .asset)
    if coin = a then some true else if coin = b then some false else none
  | .hook => do
    match ← signed t "input_is_base" .integer with
    | "1" => some true
    | "0" => some false
    | _ => none
  | .stored name => do
    let key ← signed t name .name
    match ← ρ.storage.mapAt addr "TwammOrderInputIsBase" (.name key) with
    | none => some false
    | some (.integer side) => flag side
    | _ => none
  | .auction => do
    match ← signed t "side" .integer with
    | "1" => some false
    | "2" => some true
    | _ => none

def pick (a b : Ledger.Asset) (base output : Bool) :=
  if base = output then b else a

def read (ρ : Resolution n) (t : Ticket) (f : Frame) (c : Choice) : Option Ledger.Asset := do
  let addr ← address ρ t f
  let a ← ρ.storage.assetAt addr c.base
  let b ← ρ.storage.assetAt addr c.quote
  if a = b then none
  else (inputBase ρ t addr a b c.direction).map (fun dir => pick a b dir c.output)

theorem recovered {ρ : Resolution n} {t : Ticket} {f : Frame} {c : Choice} {asset : Ledger.Asset}
    (ok : read ρ t f c = some asset) :
    ∃ addr a b dir, address ρ t f = some addr ∧ ρ.storage.assetAt addr c.base = some a ∧
      ρ.storage.assetAt addr c.quote = some b ∧ a ≠ b ∧
      inputBase ρ t addr a b c.direction = some dir ∧ pick a b dir c.output = asset := by
  simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨addr,hit,a,left,b,right,h⟩ := ok
  split at h
  · contradiction
  · obtain ⟨dir,side,eq⟩ := Option.map_eq_some_iff.mp h
    exact ⟨addr,a,b,dir,hit,left,right,‹_›,side,eq⟩

theorem opposite {a b : Ledger.Asset} (diff : a ≠ b) (dir : Bool) :
    pick a b dir false ≠ pick a b dir true ∧
    ((pick a b dir false = a ∧ pick a b dir true = b) ∨
     (pick a b dir false = b ∧ pick a b dir true = a)) := by
  cases dir <;> simp [pick,diff,Ne.symm diff]

theorem exact_input {ρ : Resolution n} {t : Ticket} {name addr : String} {a b : Ledger.Asset}
    {dir : Bool} (ok : inputBase ρ t addr a b (.input name) = some dir) :
    ∃ literal, t.args.lookup name = some literal ∧ ρ.asset literal = some (pick a b dir false) := by
  simp only [inputBase,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨text,sig,coin,hit,h⟩ := ok
  by_cases typed : (⟨name,.asset⟩ : AssetABI.Param) ∈ t.signature.params
  · simp [signed,typed] at sig
    refine ⟨text,sig,?_⟩
    split at h
    · cases h; subst coin; exact hit
    · split at h
      · cases h; subst coin; exact hit
      · contradiction
  · simp [signed,typed] at sig

theorem unknown_direction {ρ : Resolution n} {t : Ticket} {name addr key : String}
    {a b : Ledger.Asset} (arg : signed t name .name = some key)
    (missing : ρ.storage.mapAt addr "TwammOrderInputIsBase" (.name key) = none) :
    inputBase ρ t addr a b (.stored name) = none := by
  simp [inputBase,arg,missing]

end SoraSwap.AssetChoice
