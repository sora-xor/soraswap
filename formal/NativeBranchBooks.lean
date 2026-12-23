/- SPDX-License-Identifier: Apache-2.0 -/
import NativeContinuity
import SoraSwap.BranchLiquidity
import SoraSwap.BranchHistory

/-!
Recover ordered payments from a single native window and the submitted
requests. For the seven product families with branch choices, replay
every posted call from the opening book, including interleaved swaps
in a liquidity window. Other windows use the direct source calculation.
-/
namespace SoraSwap.NativeBranchBooks
open NativeContinuity (Window Continuous)
open BranchPlan (Reader Matches)
open BranchDirect (Ready direct)
open BranchReplay (replay)
open SiteCandidates (Context forget)
open SourceAudit (Reviewed fromModel)
open SourceReplay (requests)
open PostedHistory (Batch Policy posted scan)
open MultiSigner (Step invocations)
open SignerTimeline (Population)
open RequestBook (Ticket)

variable {n : Nat} {p : Population} {window : Window n} {d : Policy n}
  {model : WriterAmounts.Model n} {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)}
  {s : Ledger.State n} {xs : List (Step p n)}

/-- Hub continuity allows unrelated payments without their product books. -/
def Eligible (window : Window n) (bs : List (Batch n)) : Prop :=
  match window with
  | .hub .. => ∀ b ∈ bs, direct b.name = true
  | _ => True

def payments (window : Window n) (e : Context n) (ks : List Ticket) : Option (SiteReplay.History n) :=
  match window with
  | .liquidity c u _ => (replay (BranchLiquidity.liquidity c) e u ks).map Prod.fst
  | .auction c u _ _ => (replay (BranchPlan.auction c) e u ks).map Prod.fst
  | .bridge c u _ _ => (replay (BranchPlan.bridge c) e u ks).map Prod.fst
  | .options c u _ _ => (replay (BranchPlan.options c) e u ks).map Prod.fst
  | .perps c u _ _ => (replay (BranchPlan.market c) e u ks).map Prod.fst
  | .sales c u _ _ => (replay (BranchPlan.sale c) e u ks).map Prod.fst
  | .seeds c u _ _ => (replay (BranchPlan.seed c) e u ks).map Prod.fst
  | _ => BranchHistory.read e (fun _ => none) ks

theorem listed {α : Type} (routes : List α) (name : α → String) {root : String}
    (all : routes.all (fun r => direct (name r)) = true)
    (active : (routes.find? fun r => decide (name r = root)).isSome = true) :
    direct root = true := by
  obtain ⟨r,found⟩ := Option.isSome_iff_exists.mp active
  have selected := List.find?_some found
  have eq : name r = root := of_decide_eq_true selected
  rw [← eq]
  exact List.all_eq_true.mp all r (List.mem_of_find?_eq_some found)

theorem unframed (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) (all : ∀ b ∈ posted s xs, direct b.name = true) :
    BranchHistory.read (forget (fromModel d model ticks)) (fun _ => none) (requests s xs) =
      some (SiteJournal.payments s xs) := by
  apply (BranchHistory.batch_iff ready ok).mpr
  intro b hit
  obtain ⟨k,q,tag,_⟩ := SourceAudit.occurrence ok hit
  exact ⟨(k,q),tag,all b hit⟩

theorem fromBook {α : Type} {run : Reader n α} {step : Policy n → α → Batch n → Option α}
    {u v : α} (ok : Reviewed d model ticks s xs)
    (matchesStep : Matches run step (fun _ => true))
    (paid : scan (step d) u (posted s xs) = some v) :
    (replay run (forget (fromModel d model ticks)) u (requests s xs)).map Prod.fst =
      some (SiteJournal.payments s xs) := by
  rw [BranchReplay.checked matchesStep rfl rfl (SourceCertificate.result ok) (fun _ _ => rfl) paid]
  rfl

theorem recovered (ready : Ready model.entries model.table model.functions)
    (ok : Reviewed d model ticks s xs) (continuous : Continuous d window s xs)
    (extra : Eligible window (posted s xs)) :
    payments window (forget (fromModel d model ticks)) (requests s xs) =
      some (SiteJournal.payments s xs) := by
  have plain (allowed : ∀ e, window.allowed e = true → direct e.name = true) :
      BranchHistory.read (forget (fromModel d model ticks)) (fun _ => none) (requests s xs) =
        some (SiteJournal.payments s xs) := by
    apply unframed ready ok
    intro b hit
    obtain ⟨l,x,r,_,split,rfl,_⟩ := EdHistory.occurrence hit
    have seen : x.inv ∈ invocations xs := by
      rw [split]
      exact List.mem_filterMap.mpr ⟨.invoke x,by simp,rfl⟩
    exact allowed _ (continuous.1 _ seen)
  cases window with
  | hub => exact unframed ready ok extra
  | swaps =>
    exact plain (fun _ h => listed SwapIntent.routes (·.name) (by decide +kernel) h)
  | vault =>
    exact plain (fun _ h => listed VaultPosted.routes (·.name) (by decide +kernel) h)
  | cover =>
    exact plain (fun _ h => listed CoverPosted.routes (·.name) (by decide +kernel) h)
  | farm =>
    exact plain (fun _ h => listed FarmPosted.routes (·.name) (by decide +kernel) h)
  | referral =>
    exact plain (fun _ h => listed ReferralPosted.routes (·.name) (by decide +kernel) h)
  | escrow =>
    exact plain (fun _ h => listed EscrowPosted.routes (·.name) (by decide +kernel)
      (Option.isSome_of_any h))
  | services =>
    exact plain (fun _ h => listed OperatorPosted.routes (·.name) (by decide +kernel) h)
  | margin =>
    exact plain (fun _ h => listed MarginPosted.routes (·.name) (by decide +kernel) h)
  | redemption =>
    exact plain (fun _ h => listed RedemptionPosted.routes (·.name) (by decide +kernel) h)
  | twamm =>
    exact plain (fun _ h => listed TwammPosted.routes (·.name) (by decide +kernel) h)
  | liquidity c _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchLiquidity.liquidity_iff c) paid
  | auction c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.auction_iff c) paid
  | bridge c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.bridge_iff c) paid
  | options c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.options_iff c) paid
  | perps c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.market_iff c) paid
  | sales c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.sale_iff c) paid
  | seeds c _ _ _ =>
    obtain ⟨_,paid,_⟩ := continuous.2
    exact fromBook ok (BranchPlan.seed_iff c) paid

end SoraSwap.NativeBranchBooks
