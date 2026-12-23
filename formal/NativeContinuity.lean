/- SPDX-License-Identifier: Apache-2.0 -/
import NativeReview
import SoraSwap.N3xContinuity
import SoraSwap.SwapPosted
import SoraSwap.CoverPosted
import SoraSwap.VaultPosted
import SoraSwap.FarmPosted
import SoraSwap.ReferralPosted
import SoraSwap.EscrowPosted
import SoraSwap.OperatorPosted
import SoraSwap.MarginPosted
import SoraSwap.RedemptionPosted
import SoraSwap.LiquidityPosted
import SoraSwap.AuctionPosted
import SoraSwap.BridgePosted
import SoraSwap.TwammPosted
import SoraSwap.OptionsPosted
import SoraSwap.PerpsPosted
import SoraSwap.SalePosted
import SoraSwap.SeedPosted

/-!
An additional local check on the same compact receipt. It consumes
only posted batches, invocation identities and the selected approvals.
It checks every invocation for boundaries, including empty payments.
The opening config and state must be independently authenticated.
-/
namespace SoraSwap.NativeContinuity
open NativeInput (Notice)
open PostedHistory (Batch Policy batch posted scan)
open NativeIntentFocus (select)
open NativeDisclosure (Receipt Verification capture verifier)
open AssetIntent (Ticket)
open Iroha (AccountId)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeOwnerRules (Encoding)
open NativeSlice (rows)
open NativeCompact (Record inspect reconstruct)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)

inductive Window (n : Nat) where
  | hub (h : N3xContinuity.Hub n) (u : N3xContinuity.Cursor) (venue : Ticket → SwapIntent.Venue n)
  | swaps (pool : SwapPosted.Pool n) (start : SwapHistory.State n) (hub : Ticket → N3xIntent.Snapshot n)
  | vault {m : Nat} (c : VaultPosted.Manager n m) (start : Vault.State n m)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | cover (c : CoverPosted.Manager n) (start : CoverExecution.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | farm (c : FarmPosted.Manager n) (start : FarmCalls.Snapshot n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | referral {m : Nat} (c : ReferralPosted.Manager n m) (start : ReferralExecution.Registry n m)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | escrow (c : EscrowPosted.Manager n) (start : EscrowPosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | services {m : Nat} (c : OperatorPosted.Manager n m) (start : OperatorPosted.State n m)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | margin {m : Nat} (c : MarginPosted.Manager n m) (start : MarginPosted.State n m)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | redemption {m : Nat} (c : RedemptionPosted.Manager n m) (start : RedemptionPosted.State n m)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | liquidity (c : LiquidityPosted.Manager n) (start : LiquidityPosted.State n)
      (hub : Ticket → N3xIntent.Snapshot n)
  | auction (c : AuctionPosted.Manager n) (start : AuctionPosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | bridge (c : BridgePosted.Manager n) (start : BridgePosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | twamm (c : TwammIndexed.Manager n) (start : TwammIndexed.State c)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | options {j k : Nat} (c : OptionsPosted.Manager n j k) (start : OptionsPosted.State n j k)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | perps (c : PerpsPosted.Manager n) (start : PerpsPosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | sales (c : SalePosted.Manager n) (start : SalePosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
  | seeds (c : SeedPosted.Manager n) (start : SeedPosted.State n)
      (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {users : Directory} {s : Ledger.State n} {xs : List (Step p n)}
  {network : Bytes} {ρ : Resolution n} {book : List (Approval n)}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool} {m : Layout n}
  {fs : List AssetBinding.Function} {word : Ticket → List Site}
  {window : Window n} {d : Policy n}

def Window.venue : Window n → Ticket → SwapIntent.Venue n
  | .hub _ _ v => v
  | .swaps pool _ _ => pool.snapshot
  | .vault _ _ v _ | .cover _ _ v _ => v
  | .farm _ _ v _ | .referral _ _ v _ | .escrow _ _ v _ | .services _ _ v _ => v
  | .margin _ _ v _ | .redemption _ _ v _ => v
  | .liquidity c _ _ => c.pool.snapshot
  | .auction _ _ v _ | .bridge _ _ v _ => v
  | .twamm _ _ v _ | .options _ _ v _ => v
  | .perps _ _ v _ | .sales _ _ v _ | .seeds _ _ v _ => v

def Window.basket : Window n → Ticket → N3xIntent.Snapshot n
  | .hub h _ _ => h.quote
  | .swaps _ _ f => f
  | .vault _ _ _ f | .cover _ _ _ f => f
  | .farm _ _ _ f | .referral _ _ _ f | .escrow _ _ _ f | .services _ _ _ f => f
  | .margin _ _ _ f | .redemption _ _ _ f => f
  | .liquidity _ _ f | .auction _ _ _ f | .bridge _ _ _ f => f
  | .twamm _ _ _ f | .options _ _ _ f => f
  | .perps _ _ _ f | .sales _ _ _ f | .seeds _ _ _ f => f

def Window.initial (s : Ledger.State n) : Window n → Prop
  | .hub h u _ => N3xContinuity.Valid h u s
  | .swaps pool start _ => SwapHistory.Sound pool.market start ∧ start.ledger = s
  | .vault c start _ _ => VaultPosted.Ready c start ∧ start.ledger = s
  | .cover c start _ _ => CoverExecution.Sound c.config start ∧ start.ledger = s
  | .farm c start _ _ => FarmPosted.Ready c start ∧ start.ledger = s
  | .referral c start _ _ => ReferralPosted.Ready c start ∧ start.ledger = s
  | .escrow c start _ _ => EscrowPosted.Ready c start ∧ start.ledger = s
  | .services c start _ _ => OperatorPosted.Ready c start ∧ start.ledger = s
  | .margin c start _ _ => MarginPosted.Ready c start ∧ start.ledger = s
  | .redemption c start _ _ => RedemptionPosted.Ready c start ∧ start.ledger = s
  | .liquidity c start _ => LiquidityPosted.Ready c start ∧ start.ledger = s
  | .auction c start _ _ => AuctionPosted.Ready c start ∧ start.ledger = s
  | .bridge c start _ _ => BridgePosted.Ready c start ∧ start.ledger = s
  | .twamm c start _ _ => TwammIndexed.Ready c start ∧ start.ledger = s
  | .options c start _ _ => OptionsPosted.Ready c start ∧ start.ledger = s
  | .perps c start _ _ => PerpsPosted.Ready c start ∧ start.ledger = s
  | .sales c start _ _ => SalePosted.Ready c start ∧ start.ledger = s
  | .seeds c start _ _ => SeedPosted.Ready c start ∧ start.ledger = s

def Window.allowed (w : Window n) (e : Entry) : Bool :=
  match w with
  | .hub .. =>
    N3xContinuity.stable e.name &&
    (!e.name.startsWith "n3x.n3x_hub." || !e.mutable || (N3xIntent.route e.name).isSome) &&
    e.plan.imports.all (fun name => !name.startsWith "n3x.n3x_hub.")
  | .swaps .. => (SwapIntent.route e.name).isSome
  | .vault .. => (VaultPosted.route e.name).isSome
  | .cover .. => (CoverPosted.route e.name).isSome
  | .farm .. => (FarmPosted.route e.name).isSome
  | .referral .. => (ReferralPosted.route e.name).isSome
  | .escrow c _ _ _ => EscrowPosted.allowed c e.name
  | .services .. => (OperatorPosted.route e.name).isSome
  | .margin .. => (MarginPosted.route e.name).isSome
  | .redemption .. => (RedemptionPosted.route e.name).isSome
  | .liquidity .. => LiquidityPosted.allowed e.name
  | .auction c _ _ _ => AuctionPosted.allowed c e.name
  | .bridge c _ _ _ => BridgePosted.allowed c e.name
  | .twamm .. => (TwammPosted.route e.name).isSome
  | .options .. => (OptionsPosted.route e.name).isSome
  | .perps .. => (PerpsPosted.route e.name).isSome
  | .sales c _ _ _ => SalePosted.allowed c e.name
  | .seeds c _ _ _ => SeedPosted.allowed c e.name

def gate (w : Window n) : Notice n → Bool
  | .invoke e _ _ => w.allowed e
  | _ => true

/-- A zero-seizure liquidation can clear exposure without a payment.
    Empty notices also represent refused batches, so require a boundary
    in both cases. -/
def requiresPayment (required : String → Bool) : Notice n → Bool
  | .invoke e _ ops => !required e.name || !ops.isEmpty
  | _ => true

def visible : Notice n → Bool :=
  requiresPayment (fun name => decide (name = MarginPosted.Route.liquidate.name))

/-- A waived listing fee or a release to the vault can mutate storage
    without a payment. Neither can be reconstructed from an empty notice. -/
def bridgeVisible : Notice n → Bool :=
  requiresPayment (fun name => decide (name = BridgePosted.Route.register.name ∨
    name = BridgePosted.Route.finalize.name))

/-- A tick can publish skips, slot changes and counters without paying. -/
def twammVisible : Notice n → Bool :=
  requiresPayment (fun name => decide (name = TwammPosted.Route.tick.name))

/-- Sync, close and exercise can update a round with zero payout. -/
def optionsVisible : Notice n → Bool := requiresPayment OptionsPosted.boundary

/-- A close, position change or liquidation pass can also be silent. -/
def perpsVisible : Notice n → Bool := requiresPayment PerpsPosted.boundary

def payments (ns : List (Notice n)) := (ns.filterMap Notice.payment).map batch

def check (d : Policy n) (w : Window n) (ns : List (Notice n)) : Bool :=
  ns.all (gate w) &&
    match w with
    | .hub h u _ => (scan (N3xContinuity.step d h) u (payments ns)).isSome
    | .swaps pool start _ => (scan (SwapPosted.step d pool) start (payments ns)).isSome
    | .vault c start _ _ => (scan (VaultPosted.step d c) start (payments ns)).isSome
    | .cover c start _ _ => (scan (CoverPosted.step d c) start (payments ns)).isSome
    | .farm c start _ _ => (scan (FarmPosted.step d c) (FarmPosted.clean start) (payments ns)).isSome
    | .referral c start _ _ => (scan (ReferralPosted.step d c) start (payments ns)).isSome
    | .escrow c start _ _ => (scan (EscrowPosted.step d c) start (payments ns)).isSome
    | .services c start _ _ => (scan (OperatorPosted.step d c) start (payments ns)).isSome
    | .margin c start _ _ => (scan (MarginPosted.step d c) start (payments ns)).isSome
        && ns.all visible
    | .redemption c start _ _ => (scan (RedemptionPosted.step d c) start (payments ns)).isSome
    | .liquidity c start _ => (scan (LiquidityPosted.step d c) start (payments ns)).isSome
    | .auction c start _ _ => (scan (AuctionPosted.step d c) start (payments ns)).isSome
    | .bridge c start _ _ => (scan (BridgePosted.step d c) start (payments ns)).isSome
        && ns.all bridgeVisible
    | .twamm c start _ _ => (scan (TwammPosted.step d c) start (payments ns)).isSome
        && ns.all twammVisible
    | .options c start _ _ => (scan (OptionsPosted.step d c) start (payments ns)).isSome
        && ns.all optionsVisible
    | .perps c start _ _ => (scan (PerpsPosted.step d c) start (payments ns)).isSome
        && ns.all perpsVisible
    | .sales c start _ _ => (scan (SalePosted.step d c) start (payments ns)).isSome
    | .seeds c start _ _ => (scan (SeedPosted.step d c) start (payments ns)).isSome

theorem scope {other : Directory} (kept : AssetScope.Agree book users other)
    (network : Bytes) (ρ : Resolution n) (window : Window n) (ns : List (Notice n)) :
    check ⟨network,users,ρ,book⟩ window ns = check ⟨network,other,ρ,book⟩ window ns := by
  cases window <;> simp only [check,AssetScope.basket kept,AssetScope.swaps kept,
    AssetScope.cover kept,AssetScope.vault kept,FarmPosted.scope kept,ReferralPosted.scope kept,
    EscrowPosted.scope kept,OperatorPosted.scope kept,MarginPosted.scope kept,RedemptionPosted.scope kept,
    LiquidityPosted.scope kept,AuctionPosted.scope kept,BridgePosted.scope kept,
    TwammPosted.scope kept,OptionsPosted.scope kept,
    PerpsPosted.scope kept,SalePosted.scope kept,SeedPosted.scope kept]

theorem visibility (x : Receipt n) (required : String → Bool) :
    (NativeFocus.minimize x).notices.all (requiresPayment required) =
      x.notices.all (requiresPayment required) := by
  rw [NativeFocus.minimize,NativeFocus.reduce]
  dsimp only [NativeFocus.select]
  rw [List.all_filter]
  apply List.all_congr rfl
  intro y
  cases y <;> simp [requiresPayment,NativeInput.Notice.timing,SignerAudit.retain]

theorem focused (d : Policy n) (window : Window n) (x : Receipt n) :
    check d window (NativeFocus.minimize x).notices = check d window x.notices := by
  have flags : (NativeFocus.minimize x).notices.all (gate window) =
      x.notices.all (gate window) := by
    rw [NativeFocus.minimize,NativeFocus.reduce]
    dsimp only [NativeFocus.select]
    rw [List.all_filter]
    apply List.all_congr rfl
    intro y
    cases y <;> simp [gate,NativeInput.Notice.timing,SignerAudit.retain]
  have same : payments (NativeFocus.minimize x).notices = payments x.notices := by
    simp only [payments,NativeFocus.minimize,NativeFocus.reduce,NativeFocus.payments]
  simp only [check,flags,same,visible,bridgeVisible,twammVisible,optionsVisible,perpsVisible,visibility]

theorem actual (s : Ledger.State n) (xs : List (Step p n)) :
    payments (NativeInput.capture s (inputs xs)) = posted s xs := by
  rw [payments,NativeInput.payments,List.map_map]
  rfl

theorem calls (window : Window n) (s : Ledger.State n) (xs : List (Step p n)) :
    (NativeInput.capture s (inputs xs)).all (gate window) =
      (invocations xs).all (fun inv => window.allowed inv.entry) := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | observe e =>
      cases e with
      | send j event => cases event <;> exact ih s
      | _ => exact ih s
    | invoke x =>
      change (NativeInput.capture s (.invoke x :: inputs ys)).all (gate window) =
        (x.inv :: invocations ys).all _
      rw [NativeInput.capture]
      cases Ledger.run x.inv.auth s x.inv.ops <;> simp only [List.all_cons,gate,ih]

def Continuous (d : Policy n) (w : Window n) (s : Ledger.State n) (xs : List (Step p n)) : Prop :=
  (∀ inv ∈ invocations xs, w.allowed inv.entry = true) ∧
  match w with
  | .hub h u _ => ∃ z, scan (N3xContinuity.step d h) u (posted s xs) = some z ∧
      N3xContinuity.Checked d h u s xs z
  | .swaps pool start _ => ∃ z, scan (SwapPosted.step d pool) start (posted s xs) = some z ∧
      SwapPosted.Checked d pool start xs z
  | .vault c start _ _ => ∃ z, scan (VaultPosted.step d c) start (posted s xs) = some z ∧
      VaultPosted.Checked d c start xs z
  | .cover c start _ _ => ∃ z, scan (CoverPosted.step d c) start (posted s xs) = some z ∧
      CoverPosted.Checked d c start xs z
  | .farm c start _ _ => ∃ z, scan (FarmPosted.step d c) (FarmPosted.clean start) (posted s xs) = some z ∧
      FarmPosted.Checked d c start xs z
  | .referral c start _ _ => ∃ z, scan (ReferralPosted.step d c) start (posted s xs) = some z ∧
      ReferralPosted.Checked d c start xs z
  | .escrow c start _ _ => ∃ z, scan (EscrowPosted.step d c) start (posted s xs) = some z ∧
      EscrowPosted.Checked d c start xs z
  | .services c start _ _ => ∃ z, scan (OperatorPosted.step d c) start (posted s xs) = some z ∧
      OperatorPosted.Checked d c start xs z
  | .margin c start _ _ => ∃ z, scan (MarginPosted.step d c) start (posted s xs) = some z ∧
      MarginPosted.Checked d c start xs z ∧ (NativeInput.capture s (inputs xs)).all visible = true
  | .redemption c start _ _ => ∃ z, scan (RedemptionPosted.step d c) start (posted s xs) = some z ∧
      RedemptionPosted.Checked d c start xs z
  | .liquidity c start _ => ∃ z, scan (LiquidityPosted.step d c) start (posted s xs) = some z ∧
      LiquidityPosted.Checked d c start xs z
  | .auction c start _ _ => ∃ z, scan (AuctionPosted.step d c) start (posted s xs) = some z ∧
      AuctionPosted.Checked d c start xs z
  | .bridge c start _ _ => ∃ z, scan (BridgePosted.step d c) start (posted s xs) = some z ∧
      BridgePosted.Checked d c start xs z ∧ (NativeInput.capture s (inputs xs)).all bridgeVisible = true
  | .twamm c start _ _ => ∃ z, scan (TwammPosted.step d c) start (posted s xs) = some z ∧
      TwammPosted.Checked d c start xs z ∧ (NativeInput.capture s (inputs xs)).all twammVisible = true
  | .options c start _ _ => ∃ z, scan (OptionsPosted.step d c) start (posted s xs) = some z ∧
      OptionsPosted.Checked d c start xs z ∧ (NativeInput.capture s (inputs xs)).all optionsVisible = true
  | .perps c start _ _ => ∃ z, scan (PerpsPosted.step d c) start (posted s xs) = some z ∧
      PerpsPosted.Checked d c start xs z ∧ (NativeInput.capture s (inputs xs)).all perpsVisible = true
  | .sales c start _ _ => ∃ z, scan (SalePosted.step d c) start (posted s xs) = some z ∧
      SalePosted.Checked d c start xs z
  | .seeds c start _ _ => ∃ z, scan (SeedPosted.step d c) start (posted s xs) = some z ∧
      SeedPosted.Checked d c start xs z

theorem continuous (initial : window.initial s)
    (ok : check d window (NativeInput.capture s (inputs xs)) = true) :
    Continuous d window s xs := by
  simp only [check,calls,actual,Bool.and_eq_true] at ok
  refine ⟨List.all_eq_true.mp ok.1,?_⟩
  cases window with
  | hub h u venue =>
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,N3xContinuity.verified initial run⟩
  | swaps pool start hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,SwapPosted.verified initial run⟩
  | vault c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,VaultPosted.verified initial run⟩
  | cover c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,CoverPosted.verified initial run⟩
  | farm c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,FarmPosted.verified initial run⟩
  | referral c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,ReferralPosted.verified initial run⟩
  | escrow c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,EscrowPosted.verified initial run⟩
  | services c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,OperatorPosted.verified initial run⟩
  | margin c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨pass,shown⟩ := Bool.and_eq_true_iff.mp ok.2
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨z,run,MarginPosted.verified initial run,shown⟩
  | redemption c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,RedemptionPosted.verified initial run⟩
  | liquidity c start hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,LiquidityPosted.verified initial run⟩
  | auction c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,AuctionPosted.verified initial run⟩
  | bridge c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨pass,shown⟩ := Bool.and_eq_true_iff.mp ok.2
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨z,run,BridgePosted.verified initial run,shown⟩
  | twamm c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨pass,shown⟩ := Bool.and_eq_true_iff.mp ok.2
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨z,run,TwammPosted.verified initial run,shown⟩
  | options c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨pass,shown⟩ := Bool.and_eq_true_iff.mp ok.2
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨z,run,OptionsPosted.verified initial run,shown⟩
  | perps c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨pass,shown⟩ := Bool.and_eq_true_iff.mp ok.2
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp pass
    exact ⟨z,run,PerpsPosted.verified initial run,shown⟩
  | sales c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,SalePosted.verified initial run⟩
  | seeds c start venue hub =>
    obtain ⟨initial,rfl⟩ := initial
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp ok.2
    exact ⟨z,run,SeedPosted.verified initial run⟩

private theorem visible_call {l r : List (Step p n)} {x : MultiSigner.Call n}
    {required : String → Bool} (label : required x.inv.entry.name = true)
    (ok : (NativeInput.capture s (inputs (l ++ .invoke x :: r))).all (requiresPayment required) = true) :
    x.inv.ops ≠ [] ∧ ∃ t, Ledger.run x.inv.auth (MultiSigner.ledger s l) x.inv.ops = some t := by
  induction l generalizing s with
  | nil =>
    change (NativeInput.capture s (.invoke x :: inputs r)).all (requiresPayment required) = true at ok
    rw [NativeInput.capture] at ok
    cases result : Ledger.run x.inv.auth s x.inv.ops with
    | none => simp [result,requiresPayment,label] at ok
    | some t =>
      refine ⟨?_,t,result⟩
      intro empty
      simp only [result,List.all_cons,Bool.and_eq_true] at ok
      have seen := ok.1
      simp [requiresPayment,label,empty] at seen
  | cons y l ih =>
    cases y with
    | observe e =>
      apply ih
      cases e with
      | send j event => cases event <;> exact ok
      | _ => exact ok
    | invoke y =>
      change (NativeInput.capture s (.invoke y :: inputs (l ++ .invoke x :: r))).all (requiresPayment required) = true at ok
      apply ih (s := Ledger.commit y.inv.auth s y.inv.ops)
      rw [NativeInput.capture] at ok
      unfold Ledger.commit
      cases result : Ledger.run y.inv.auth s y.inv.ops <;> rw [result] at ok <;>
        exact (Bool.and_eq_true_iff.mp ok).2

/-- Every liquidation in a continuous margin interval has a real payment.
    It is covered by the per-call proof and cannot recur at the end,
    even under a different grant. -/
theorem liquidation {k : Nat} {c : MarginPosted.Manager n k} {start : MarginPosted.State n k}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (good : Continuous d (.margin c start venue hub) start.ledger xs)
    (split : xs = l ++ .invoke x :: r)
    (label : x.inv.entry.name = MarginPosted.Route.liquidate.name) :
    ∃ z u v a actor id change,
      scan (MarginPosted.step d c) start (posted start.ledger xs) = some z ∧
      MarginPosted.At c start u (MultiSigner.ledger start.ledger l) ∧
      Ledger.run x.inv.auth u.ledger x.inv.ops = some v.ledger ∧
      MarginPosted.Applied d c u x v a .liquidate actor id .liquidate change ∧
      ∀ who auth, MarginExecution.Projection.execute c.config auth z id who .liquidate = none := by
  obtain ⟨_,z,run,h,all⟩ := good
  rw [split] at all
  unfold visible at all
  obtain ⟨active,t,ran⟩ := visible_call (x := x) (by simp [label]) all
  obtain ⟨u,v,a,route,actor,id,i,change,_,_,_,pre,post,app,later⟩ :=
    h.each l x r t split ran active
  have equal := app.entry.symm.trans label
  have isLiquidation : route = .liquidate := by cases route <;> first | rfl | contradiction
  subst route
  have fields := app.fields
  have action : i = .liquidate := by cases i <;> first | rfl | contradiction
  subst i
  exact ⟨z,u,v,a,actor,id,change,run,pre,by rw [pre.ledger,post.ledger,ran],app,
    app.no_repeat pre.ready later h.closing.ready⟩

/-- Every registration or finalization in a continuous local bridge
    interval has an actual, nonempty payment and a matching state transition. -/
theorem bridge_payment {c : BridgePosted.Manager n} {start : BridgePosted.State n}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (good : Continuous d (.bridge c start venue hub) start.ledger xs)
    (split : xs = l ++ .invoke x :: r)
    (label : x.inv.entry.name = BridgePosted.Route.register.name ∨
      x.inv.entry.name = BridgePosted.Route.finalize.name) :
    x.inv.ops ≠ [] ∧ ∃ z u v a route actor i,
      scan (BridgePosted.step d c) start (posted start.ledger xs) = some z ∧
      BridgePosted.At c start u (MultiSigner.ledger start.ledger l) ∧
      Ledger.run x.inv.auth u.ledger x.inv.ops = some v.ledger ∧
      BridgePosted.Applied d c u x v a route actor i ∧ BridgePosted.History c v z := by
  obtain ⟨_,z,run,h,all⟩ := good
  rw [split] at all
  unfold bridgeVisible at all
  obtain ⟨active,t,ran⟩ := visible_call (x := x) (decide_eq_true label) all
  obtain ⟨u,v,a,route,actor,i,_,_,_,pre,post,app,later⟩ := h.each l x r t split ran active
  exact ⟨active,z,u,v,a,route,actor,i,run,pre,by rw [pre.ledger,post.ledger,ran],app,later⟩

theorem tick_payment {c : TwammIndexed.Manager n} {start : TwammIndexed.State c}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (good : Continuous d (.twamm c start venue hub) start.ledger xs)
    (split : xs = l ++ .invoke x :: r)
    (label : x.inv.entry.name = TwammPosted.Route.tick.name) :
    x.inv.ops ≠ [] ∧ ∃ u v a actor,
      TwammPosted.At c start u (MultiSigner.ledger start.ledger l) ∧
      Ledger.run x.inv.auth u.ledger x.inv.ops = some v.ledger ∧
      TwammPosted.Applied d c u x v a .tick actor .tick := by
  obtain ⟨_,_,_,h,all⟩ := good
  rw [split] at all
  unfold twammVisible at all
  obtain ⟨active,t,ran⟩ := visible_call (x := x) (by simp [label]) all
  obtain ⟨u,v,a,route,actor,i,_,_,_,pre,post,app,_⟩ := h.each l x r t split ran active
  have name := app.entry.symm.trans label
  have tick : route = .tick := by cases route <;> first | rfl | contradiction
  subst route
  have fields := app.fields
  have call : i = .tick := by cases i <;> first | rfl | contradiction
  subst i
  exact ⟨active,u,v,a,actor,pre,by rw [pre.ledger,post.ledger,ran],app⟩

theorem options_payment {j k : Nat} {c : OptionsPosted.Manager n j k}
    {start : OptionsPosted.State n j k}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (good : Continuous d (.options c start venue hub) start.ledger xs)
    (split : xs = l ++ .invoke x :: r)
    (label : OptionsPosted.boundary x.inv.entry.name = true) :
    x.inv.ops ≠ [] ∧ ∃ u v a route actor i,
      OptionsPosted.At c start u (MultiSigner.ledger start.ledger l) ∧
      Ledger.run x.inv.auth u.ledger x.inv.ops = some v.ledger ∧
      OptionsPosted.Applied d c u x v a route actor i := by
  obtain ⟨_,_,_,h,all⟩ := good
  rw [split] at all
  unfold optionsVisible at all
  obtain ⟨active,t,ran⟩ := visible_call (x := x) label all
  obtain ⟨u,v,a,route,actor,i,_,_,_,pre,post,app,_⟩ := h.each l x r t split ran active
  exact ⟨active,u,v,a,route,actor,i,pre,by rw [pre.ledger,post.ledger,ran],app⟩

theorem perps_payment {c : PerpsPosted.Manager n}
    {start : PerpsPosted.State n}
    {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (good : Continuous d (.perps c start venue hub) start.ledger xs)
    (split : xs = l ++ .invoke x :: r)
    (label : PerpsPosted.boundary x.inv.entry.name = true) :
    x.inv.ops ≠ [] ∧ ∃ u v a route actor i,
      PerpsPosted.At c start u (MultiSigner.ledger start.ledger l) ∧
      Ledger.run x.inv.auth u.ledger x.inv.ops = some v.ledger ∧
      PerpsPosted.Applied d c u x v a route actor i := by
  obtain ⟨_,_,_,h,all⟩ := good
  rw [split] at all
  unfold perpsVisible at all
  obtain ⟨active,t,ran⟩ := visible_call (x := x) label all
  obtain ⟨u,v,a,route,actor,i,_,_,_,pre,post,app,_⟩ := h.each l x r t split ran active
  exact ⟨active,u,v,a,route,actor,i,pre,by rw [pre.ledger,post.ledger,ran],app⟩

def audit (table : List Rule) (fs : List AssetBinding.Function) (host : Bool) (cfg : Verification)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (word : Ticket → List Site)
    (window : Window n) (book : List (Approval n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) : Option Record :=
  let d := PostedHistory.Policy.mk network users ρ (select x.notices book)
  if check d window x.notices then
    NativeReview.audit table fs host cfg network users ρ word window.venue window.basket
      book chain enc protect m x
  else none

/-- Opening grants and old per-call payment records are unnecessary for this decision.
    The initial state invariant is still a premise for the full history theorem. -/
theorem clean_farm {host : Bool} {cfg : Verification} {x : Receipt n}
    (c : FarmPosted.Manager n) (start : FarmCalls.Snapshot n)
    (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n) :
    audit table fs host cfg network users ρ word (.farm c (FarmPosted.clean start) venue hub)
        book chain enc protect m x =
      audit table fs host cfg network users ρ word (.farm c start venue hub)
        book chain enc protect m x := by
  have same : gate (.farm c (FarmPosted.clean start) venue hub) = gate (.farm c start venue hub) := by
    funext y
    cases y <;> rfl
  simp only [audit,check,same]
  rfl

theorem independent {other : List (Approval n)} {x y : Receipt n} {host : Bool} {cfg : Verification}
    (history : NativeFocus.minimize x = NativeFocus.minimize y)
    (approvals : select x.notices book = select y.notices other) :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
      audit table fs host cfg network users ρ word window other chain enc protect m y := by
  rw [audit,audit,approvals,NativeReview.independent history approvals]
  rw [← focused _ window x,history,focused]

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record),
    window.initial s →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    audit table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    let kept := select (NativeInput.capture s (inputs xs)) book
    Continuous ⟨network,users,ρ,kept⟩ window s xs ∧
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧
      NativeIntent.Linked entries table AssetSignatures.all network users ρ
        kept s xs chain enc protect m pre e post ∧
      NativeReview.Position table fs network users ρ word window.venue window.basket
        kept s xs m pre e post

theorem verified (prior : NativeReview.Checked entries table fs) :
    Checked entries table fs := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out
    initial codec start safe budget exec made
  dsimp only [audit] at made
  split at made
  · rename_i ok
    exact ⟨continuous initial ok,prior network users ρ word window.venue window.basket book s xs
      chain enc protect m w cs rs z out codec start safe budget exec made⟩
  · contradiction

end SoraSwap.NativeContinuity
