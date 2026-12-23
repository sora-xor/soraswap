/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteCandidates
import SoraSwap.BridgePosted
import SoraSwap.SalePosted
import SoraSwap.AuctionPosted
import SoraSwap.SeedPosted
import SoraSwap.EscrowPosted
import SoraSwap.OptionsPosted
import SoraSwap.PerpsPosted
import SoraSwap.LiquidityPosted

/-!
Recompute product payments and the next book without any proposed
instruction list, approval book or source path. For each supported
method the old product step is exactly this calculation together with
the independent approval check and equality of all proposed payments.
-/
namespace SoraSwap.BranchPlan
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open Ledger (Op)
open PostedHistory (Policy Batch lookup)

abbrev Reader (n : Nat) (α : Type) :=
  Resolution n → String → α → Ticket → Option (List (Op n) × α)

def Matches {n : Nat} {α : Type} (run : Reader n α)
    (step : Policy n → α → Batch n → Option α) (enabled : String → Bool) :=
  ∀ d s b z, enabled b.name = true →
    (step d s b = some z ↔ ∃ a, lookup d b = some a ∧
      run d.resolve (d.users a.ticket.key).account s a.ticket = some (b.ops,z))

variable {n m p : Nat}

def auction (c : AuctionPosted.Manager n) : Reader n (AuctionPosted.State n) :=
  fun ρ who s t => do
    let r ← AuctionPosted.route t.signature.root
    let actor ← ρ.account who
    let (id,i) ← AuctionPosted.read c t r
    let slot := c.now t
    let plan ← AuctionPosted.prepare c s actor slot id i
    if t.address = c.address ∧ c.assetOps t = true ∧ s.slot ≤ slot then
      return (plan.ops,⟨← Ledger.run (fun _ _ => true) s.ledger plan.ops,slot,plan.book,plan.paid⟩)
    else none

theorem auction_iff (c : AuctionPosted.Manager n) :
    Matches (auction c) (fun d => AuctionPosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [AuctionPosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [AuctionPosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',auction,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp [Option.bind_eq_some_iff] <;> grind

def intent (c : EscrowPosted.Manager n) : Reader n (EscrowPosted.State n) :=
  fun ρ who s t => do
    let r ← EscrowPosted.route t.signature.root
    let actor ← ρ.account who
    let (id,i) ← EscrowPosted.read c ρ t r
    if t.address = c.address ∧ r.venue = c.venue ∧ s.slot ≤ c.now t then
      let out ← EscrowExecution.Projection.execute c.venue c.config
        (EscrowPosted.context c t actor (fun _ _ => true)) s.book id i
      return (EscrowJournal.record c.config out.state id,⟨out.state,c.now t⟩)
    else none

theorem intent_iff (c : EscrowPosted.Manager n) :
    Matches (intent c) (fun d => EscrowPosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [EscrowPosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [EscrowPosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',intent,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split
    · simp only [Option.bind_eq_some_iff]
      apply exists_congr
      intro out
      split <;> simp <;> grind
    simp

def seed (c : SeedPosted.Manager n) : Reader n (SeedPosted.State n) :=
  fun ρ who s t => do
    let r ← SeedPosted.route t.signature.root
    let actor ← ρ.account who
    let i ← SeedPosted.read c t r
    let choice ← SeedPosted.plan c s actor (c.now t) i
    let ops := choice.val.2
    if t.address = c.address ∧ r.mode = c.mode ∧ c.assetOps t = true ∧
        SeedPosted.enabled c ∧ s.slot ≤ c.now t ∧ ops ≠ [] then
      return (ops,choice.val.1 (← Ledger.run (fun _ _ => true) s.ledger ops))
    else none

theorem seed_iff (c : SeedPosted.Manager n) :
    Matches (seed c) (fun d => SeedPosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [SeedPosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [SeedPosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',seed,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp [Option.bind_eq_some_iff] <;> grind

def market (c : PerpsPosted.Manager n) : Reader n (PerpsPosted.State n) :=
  fun ρ who s t => do
    let r ← PerpsPosted.route t.signature.root
    let actor ← ρ.account who
    let i ← PerpsPosted.read ρ t r
    let choice ← PerpsPosted.plan c s.book actor (c.now t) i
    let ops := choice.val.2
    if t.address = c.address ∧ c.assetOps t = true ∧ s.slot ≤ c.now t ∧
        ops ≠ [] ∧ PerpsPosted.Exact c choice.val.1 then
      return (ops,⟨← Ledger.run (fun _ _ => true) s.ledger ops,c.now t,choice.val.1⟩)
    else none

theorem market_iff (c : PerpsPosted.Manager n) :
    Matches (market c) (fun d => PerpsPosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [PerpsPosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [PerpsPosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',market,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp [Option.bind_eq_some_iff] <;> grind

def options (c : OptionsPosted.Manager n m p) : Reader n (OptionsPosted.State n m p) :=
  fun ρ who s t => do
    let r ← OptionsPosted.route t.signature.root
    let actor ← ρ.account who
    let i ← OptionsPosted.read c ρ t r
    let choice ← OptionsPosted.plan c s t actor i
    let leg ← OptionsCustody.Projection.prepare c.config s.cash actor choice.val
    if t.address = c.address ∧ OptionsPosted.grant c t r = true ∧ s.slot ≤ c.now t ∧
        0 < leg.amount ∧ leg.account ≠ c.config.factory then
      let op := OptionsPosted.payment c.config leg
      let l ← Ledger.step (fun _ _ => true) s.ledger op
      return ([op],OptionsPosted.write s (c.now t) ⟨l,leg.next⟩ i)
    else none

theorem options_iff (c : OptionsPosted.Manager n m p) :
    Matches (options c) (fun d => OptionsPosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [OptionsPosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [OptionsPosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',options,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp [Option.bind_eq_some_iff] <;> grind

/-- A zero side of the pair does not produce a transfer. Withdrawal
    uses the rounded reserve outputs and collection the settled fees. -/
def pair {c : LiquidityPosted.Manager n} {s : LiquidityPosted.State n} {actor : Fin n}
    {raw : String} {change : LiquidityPosted.Change}
    (p : LiquidityPosted.Pick c s actor raw change) : Option (List (Op n)) :=
  match (generalizing := false) change with
  | .add _ x y _ _ => some (LiquidityPosted.legs s.market actor s.market.vault x y)
  | .remove shares => do
    let (x,y) ← Liquidity.Projection.withdraw p.base p.quote shares c.cfg.baseTick c.cfg.quoteTick
    return LiquidityPosted.legs s.market s.market.vault actor x.2 y.2
  | .collect =>
    let out := Liquidity.Projection.collectPair p.base p.quote c.cfg.baseTick c.cfg.quoteTick
    some (LiquidityPosted.legs s.market s.market.vault actor out.1.2 out.2.2)

theorem pair_exact {c : LiquidityPosted.Manager n} {s z : LiquidityPosted.State n}
    {actor : Fin n} {raw : String} {change : LiquidityPosted.Change}
    {p : LiquidityPosted.Pick c s actor raw change} {ops : List (Op n)}
    (effect : LiquidityPosted.Effect p ops z) : pair p = some ops := by
  cases effect with
  | add kind _ _ _ order _ => simp [pair,kind,order]
  | remove kind _ outputs order _ => simp [pair,kind,outputs,order]
  | collect kind outputs order _ => simp [pair,kind,outputs,order]

def liquidity (c : LiquidityPosted.Manager n) : Reader n (LiquidityPosted.State n) :=
  fun ρ who s t => do
    let r ← LiquidityPosted.route t.signature.root
    let actor ← ρ.account who
    let (raw,change) ← LiquidityPosted.read c t r
    if t.address = c.pool.poolAddress ∧ c.assetOps t then
      let pos ← LiquidityPosted.pick c s actor raw change
      let ops ← pair pos
      let out ← LiquidityPosted.execute pos ops
      return (ops,out.val)
    else none

theorem liquidity_iff (c : LiquidityPosted.Manager n) :
    Matches (liquidity c) (fun d => LiquidityPosted.step d c)
      (fun name => (SwapIntent.route name).isNone) := by
  intro d s b z enabled
  have no : SwapIntent.route b.name = none := Option.isNone_iff_eq_none.mp enabled
  cases selected : lookup d b with
  | none => simp [LiquidityPosted.step,no,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [LiquidityPosted.step,no,Option.isSome_none,Bool.false_eq_true,ite_false,
      selected,Option.bind_eq_bind,Option.bind_some,Option.some.injEq,exists_eq_left',
      liquidity,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split
    · simp only [Option.bind_eq_some_iff]
      apply exists_congr
      intro pos
      apply and_congr_right
      intro _
      constructor
      · rintro ⟨out,run,eq⟩
        exact ⟨_,pair_exact out.property,out,run,by cases eq; rfl⟩
      rintro ⟨ops,_,out,run,eq⟩
      cases eq
      exact ⟨out,run,rfl⟩
    simp

def sale (c : SalePosted.Manager n) : Reader n (SalePosted.State n) :=
  fun ρ who s t => do
    let r ← SalePosted.route t.signature.root
    let actor ← ρ.account who
    let i ← SalePosted.read c ρ t r
    let plan ← SalePosted.prepare c s actor (c.now t) i
    if t.address = c.address ∧ c.assetOps t = true ∧ s.slot ≤ c.now t then
      return (plan.ops,plan.out)
    else none

theorem sale_iff (c : SalePosted.Manager n) :
    Matches (sale c) (fun d => SalePosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [SalePosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [SalePosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',sale,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp <;> grind

def bridge (c : BridgePosted.Manager n) : Reader n (BridgePosted.State n) :=
  fun ρ who s t => do
    let r ← BridgePosted.route t.signature.root
    let actor ← ρ.account who
    let i ← BridgePosted.read c ρ t actor r
    let op ← BridgePosted.payment c s actor i
    if t.address = c.address ∧ c.assetOps t = true then
      let l ← Ledger.step (fun _ _ => true) s.ledger op
      return ([op],BridgePosted.write c s actor l i)
    else none

theorem bridge_iff (c : BridgePosted.Manager n) :
    Matches (bridge c) (fun d => BridgePosted.step d c) (fun _ => true) := by
  intro d s b z _
  cases selected : lookup d b with
  | none => simp [BridgePosted.step,selected]
  | some a =>
    obtain ⟨_,_,_,root,_⟩ := PostedHistory.lookup_iff.mp selected
    simp only [BridgePosted.step,selected,Option.bind_eq_bind,Option.bind_some,
      Option.some.injEq,exists_eq_left',bridge,root,Option.bind_eq_some_iff]
    repeat (apply exists_congr; intro; apply and_congr_right; intro)
    split <;> split <;> simp [Option.bind_eq_some_iff] <;> grind

end SoraSwap.BranchPlan
