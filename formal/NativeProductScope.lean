/- SPDX-License-Identifier: Apache-2.0 -/
import NativeContinuity
import SoraSwap.PostedLeg

/-! Require a replay by the product responsible for each payment.
    In particular, the hub isolation test for an outside payment cannot
    stand in for the outside product's own transition. -/
namespace SoraSwap.NativeProductScope
open NativeContinuity (Continuous Window)
open PostedHistory (Batch Policy batch posted scan)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open AssetAccess (Entry)

variable {n : Nat} {p : Population} {s t : Ledger.State n}
  {d : Policy n} {w : Window n} {xs l r : List (Step p n)} {x : Call n}

/-- The usual window admission checks all other product names. The
    hub window also allows outside calls for its isolation theorem. -/
def localName : Window n → String → Bool
  | .hub .. => fun name => (N3xIntent.route name).isSome
  | _ => fun _ => true

def strict (w : Window n) (bs : List (Batch n)) :=
  bs.all fun b => localName w b.name

theorem names {bs cs : List (Batch n)} (same : bs.map Batch.name = cs.map Batch.name) :
    strict w bs = strict w cs := by
  have replace (ys : List (Batch n)) : strict w ys = (ys.map Batch.name).all (localName w) := by
    simp [strict,List.all_map,Function.comp_def]
  rw [replace,same,← replace]

theorem outside {h : N3xContinuity.Hub n} {u venue} {bs : List (Batch n)}
    {b : Batch n} (hit : b ∈ bs) (miss : N3xIntent.route b.name = none) :
    strict (.hub h u venue) bs = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have found := List.all_eq_true.mp pass b hit
  simp [localName,miss] at found

/-- The product step receives the entire ordered batch. Its state just
    before the call results from processing the actual committed prefix. -/
def Applied {α : Type} (step : α → Batch n → Option α) (initial : α)
    (before after : List (Batch n)) (b : Batch n) : Prop :=
  ∃ u v z, scan step initial before = some u ∧ step u b = some v ∧ scan step v after = some z

def Replay (d : Policy n) (before after : List (Batch n)) (b : Batch n) : Window n → Prop
  | .hub h u _ => Applied (N3xContinuity.step d h) u before after b
  | .swaps pool start _ => Applied (SwapPosted.step d pool) start before after b
  | .vault c start _ _ => Applied (VaultPosted.step d c) start before after b
  | .cover c start _ _ => Applied (CoverPosted.step d c) start before after b
  | .farm c start _ _ => Applied (FarmPosted.step d c) (FarmPosted.clean start) before after b
  | .referral c start _ _ => Applied (ReferralPosted.step d c) start before after b
  | .escrow c start _ _ => Applied (EscrowPosted.step d c) start before after b
  | .services c start _ _ => Applied (OperatorPosted.step d c) start before after b
  | .margin c start _ _ => Applied (MarginPosted.step d c) start before after b
  | .redemption c start _ _ => Applied (RedemptionPosted.step d c) start before after b
  | .liquidity c start _ => Applied (LiquidityPosted.step d c) start before after b
  | .auction c start _ _ => Applied (AuctionPosted.step d c) start before after b
  | .bridge c start _ _ => Applied (BridgePosted.step d c) start before after b
  | .twamm c start _ _ => Applied (TwammPosted.step d c) start before after b
  | .options c start _ _ => Applied (OptionsPosted.step d c) start before after b
  | .perps c start _ _ => Applied (PerpsPosted.step d c) start before after b
  | .sales c start _ _ => Applied (SalePosted.step d c) start before after b
  | .seeds c start _ _ => Applied (SeedPosted.step d c) start before after b

def Local (d : Policy n) (w : Window n) (s : Ledger.State n)
    (l : List (Step p n)) (x : Call n) (t : Ledger.State n) (r : List (Step p n)) : Prop :=
  w.allowed x.inv.entry = true ∧ localName w x.inv.entry.name = true ∧
    Replay d (posted s l) (posted t r) (batch x) w

theorem applied {α : Type} {step : α → Batch n → Option α} {a z : α}
    (ok : scan step a (posted s xs) = some z)
    (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    Applied step a (posted s l) (posted t r) (batch x) := by
  obtain ⟨u,v,init,atX,finish⟩ := PostedHistory.atCall ok split ran active
  exact ⟨u,v,z,init,atX,finish⟩

theorem localReplay (report : Continuous d w s xs) (pass : strict w (posted s xs) = true)
    (split : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) :
    Local d w s l x t r := by
  have member : batch x ∈ posted s xs := by
    rw [PostedHistory.occurrence split ran active]
    simp
  have called : x.inv ∈ MultiSigner.invocations xs := by
    rw [split]
    simp [MultiSigner.invocations]
  refine ⟨report.1 _ called,List.all_eq_true.mp pass _ member,?_⟩
  have checked := report.2
  cases w <;> obtain ⟨z,ok,_⟩ := checked <;> exact applied ok split ran active

theorem priced {h : N3xContinuity.Hub n} {start venue}
    (ok : Local d (.hub h start venue) s l x t r) :
    ∃ route u v a requirement plan, N3xIntent.route (batch x).name = some route ∧
      scan (N3xContinuity.step d h) start (posted s l) = some u ∧
      PostedHistory.lookup d (batch x) = some a ∧ a.ticket.address = h.address ∧
      h.expected a.ticket = u.book ∧
      N3xIntent.price ⟨h.config,h.context a.ticket,u.book⟩ route d.users d.resolve a.ticket =
        some (requirement,plan) ∧ plan.ops = x.inv.ops ∧
      N3xContinuity.step d h u (batch x) = some v := by
  obtain ⟨_,belongs,u,v,_,prior,step,_⟩ := ok
  have present : (N3xIntent.route (batch x).name).isSome = true := belongs
  obtain ⟨route,found⟩ := Option.isSome_iff_exists.mp present
  have exactStep := step
  rw [N3xContinuity.step,found] at step
  obtain ⟨a,lookup,yes⟩ := Option.bind_eq_some_iff.mp step
  split at yes
  · rename_i valid
    obtain ⟨⟨requirement,plan⟩,priced,hit⟩ := Option.bind_eq_some_iff.mp yes
    dsimp only at hit
    split at hit
    · rename_i same
      exact ⟨route,u,v,a,requirement,plan,found,prior,lookup,valid.1,valid.2,priced,same,exactStep⟩
    · contradiction
  · contradiction

end SoraSwap.NativeProductScope
