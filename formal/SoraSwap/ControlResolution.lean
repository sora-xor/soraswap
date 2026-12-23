/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PerpsPosted
import SoraSwap.TwammPosted
import SoraSwap.SalePosted
import SoraSwap.EscrowPosted

/-!
Computing a product step to recover its controls only needs account and
asset resolution. Replacing storage readers preserves both acceptance
and rejection for the same approvals, manager and opening state. The
separate source operand checks still consult the installed readers.
-/
namespace SoraSwap.ControlResolution
open AssetInstruction (Resolution Instances)
open PostedHistory (Policy)

variable {n : Nat}

theorem issue (ρ : Resolution n) (st : Instances n) :
    AssetInstruction.issue {ρ with storage := st} = AssetInstruction.issue ρ := by
  have account : AssetInstruction.Account.get {ρ with storage := st} =
      AssetInstruction.Account.get ρ := by
    funext _ _ x
    cases x <;> rfl
  have asset : AssetInstruction.Asset.get {ρ with storage := st} =
      AssetInstruction.Asset.get ρ := by
    funext _ x
    cases x <;> rfl
  funext _ _ x
  cases x <;> simp only [AssetInstruction.issue,account,asset]

theorem compile (ρ : Resolution n) (st : Instances n) (network users sigs) :
    AssetPermit.compile network users sigs {ρ with storage := st} =
      AssetPermit.compile network users sigs ρ := by
  funext a
  simp only [AssetPermit.compile,issue]

theorem lookup (d : Policy n) (st : Instances n) :
    PostedHistory.lookup {d with resolve := {d.resolve with storage := st}} =
      PostedHistory.lookup d := by
  funext b
  simp only [PostedHistory.lookup,compile]

theorem perps_read (ρ : Resolution n) (st : Instances n) :
    PerpsPosted.read {ρ with storage := st} = PerpsPosted.read ρ := by
  funext _ r
  cases r <;> rfl

theorem sale_read (ρ : Resolution n) (st : Instances n) (c : SalePosted.Manager n) :
    SalePosted.read c {ρ with storage := st} = SalePosted.read c ρ := by
  funext _ r
  cases r <;> rfl

theorem escrow_read (ρ : Resolution n) (st : Instances n) (c : EscrowPosted.Manager n) :
    EscrowPosted.read c {ρ with storage := st} = EscrowPosted.read c ρ := by
  funext _ r
  cases r <;> rfl

theorem perps (d : Policy n) (st : Instances n) (c : PerpsPosted.Manager n) :
    PerpsPosted.step {d with resolve := {d.resolve with storage := st}} c =
      PerpsPosted.step d c := by
  funext s b
  simp only [PerpsPosted.step,lookup,perps_read]

theorem twamm (d : Policy n) (st : Instances n) (c : TwammIndexed.Manager n) :
    TwammPosted.step {d with resolve := {d.resolve with storage := st}} c =
      TwammPosted.step d c := by
  funext s b
  simp only [TwammPosted.step,lookup]

theorem sale (d : Policy n) (st : Instances n) (c : SalePosted.Manager n) :
    SalePosted.step {d with resolve := {d.resolve with storage := st}} c =
      SalePosted.step d c := by
  funext s b
  simp only [SalePosted.step,lookup,sale_read]

theorem escrow (d : Policy n) (st : Instances n) (c : EscrowPosted.Manager n) :
    EscrowPosted.step {d with resolve := {d.resolve with storage := st}} c =
      EscrowPosted.step d c := by
  funext s b
  simp only [EscrowPosted.step,lookup,escrow_read]

end SoraSwap.ControlResolution
