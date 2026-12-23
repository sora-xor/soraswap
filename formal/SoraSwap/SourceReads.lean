/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceBatch
import SoraSwap.AmountPrivacy

/-! Limit position-indexed observations to the signed ticket's own address
    and the indices in its path. Both successful and failed predictions
    are invariant under arbitrary changes to the rest of these tables. -/
namespace SoraSwap.SourceReads
open AmountPrivacy (Agrees replace)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open SourceWrite (principal account quantity emit)
open SourceBatch (line build quote Tick)
open WriterAmounts (Model)
open AssetBinding (Binding)

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {i : Nat}
  {ss : List AssetPath.Site} {m : Model n}

theorem operands (same : Agrees ρ τ t i) (b : Binding) (key : String) :
    principal ρ t i b key = principal (replace ρ τ) t i b key := by
  unfold principal
  rw [show AssetPrincipal.read ρ t i = AssetPrincipal.read (replace ρ τ) t i from
    funext (AmountPrivacy.principal same)]

theorem amount (same : Agrees ρ τ t i) (b : Binding) (coin : Ledger.Asset) :
    quantity ρ t i b coin = quantity (replace ρ τ) t i b coin := by
  unfold quantity
  split
  · rfl
  split
  · exact AmountRead.evaluate_congr same.1 same.2
  split
  · exact AmountFormula.evaluate_congr rfl same.1 same.2
  split
  · exact AmountLocal.evaluate_congr rfl same.1 same.2
  rfl

theorem instruction (same : Agrees ρ τ t i) (b : Binding) :
    emit ρ t i b = emit (replace ρ τ) t i b := by
  have who : account ρ t i b = account (replace ρ τ) t i b := by
    funext key
    rw [account,account,operands same]
  simp only [emit,operands same,amount same,who]

theorem batch (same : ∀ j, i ≤ j → j < i + ss.length → Agrees ρ τ t j) :
    build m ρ t i ss = build m (replace ρ τ) t i ss := by
  induction ss generalizing i with
  | nil => rfl
  | cons site rest ih =>
    have tail := ih (i := i+1) (fun j l h => same j (by omega) (by simp; omega))
    have now : emit ρ t i = emit (replace ρ τ) t i :=
      funext (instruction (same i (by omega) (by simp)))
    rw [build,build,tail,line,line,now]

theorem plan (same : ∀ j, j < (m.word t).length → Agrees ρ τ t j)
    (users : MultiSigner.Directory) (ticks : Ticket → Option (Tick n)) :
    quote m users ρ ticks t = quote m users (replace ρ τ) ticks t := by
  have price (r : SwapIntent.Route) :
      SwapIntent.price (m.pool t) r users ρ t = SwapIntent.price (m.pool t) r users (replace ρ τ) t := by
    cases r <;> rfl
  have hub (r : N3xIntent.Route) :
      N3xIntent.price (m.hub t) r users ρ t = N3xIntent.price (m.hub t) r users (replace ρ τ) t := by
    cases r <;> rfl
  have ordinary := batch (m := m) (ss := m.word t) (i := 0) (fun j _ h => same j (by simpa using h))
  simp only [quote,price,hub,ordinary]

end SoraSwap.SourceReads
