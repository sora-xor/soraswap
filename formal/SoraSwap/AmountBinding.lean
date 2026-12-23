/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountLocal

/-! Additional checks on top of signed quantity fields and product replay.
    An unobserved value at a recognized site always rejects. -/
namespace SoraSwap.AmountBinding
open AssetBinding (Binding)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open LedgerScale (amount)

variable {n : Nat} {ρ τ : Resolution n} {t : Ticket} {i : Nat}
  {b : Binding} {op : Ledger.Op n}

def check (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (op : Ledger.Op n) :=
  ((AmountRead.select b).all fun p =>
    decide (0 < amount op.action ∧ AmountRead.evaluate ρ t p.1 p.2 i = some (amount op.action))) &&
  ((AmountFormula.select b).all fun p =>
    decide (AmountFormula.evaluate ρ t p.1 p.2 i op.asset = some (amount op.action))) &&
  ((AmountLocal.select b).all fun p =>
    decide (AmountLocal.evaluate ρ t p.1 p.2 i op.asset = some (amount op.action)))

structure Bound (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (op : Ledger.Op n) : Prop where
  mapped : ∀ f r, AmountRead.select b = some (f,r) → 0 < amount op.action ∧
    AmountRead.evaluate ρ t f r i = some (amount op.action)
  formula : ∀ f r, AmountFormula.select b = some (f,r) →
    AmountFormula.evaluate ρ t f r i op.asset = some (amount op.action)
  product : ∀ f r, AmountLocal.select b = some (f,r) →
    AmountLocal.evaluate ρ t f r i op.asset = some (amount op.action)

theorem check_iff : check ρ t b i op = true ↔ Bound ρ t b i op := by
  simp only [check,Bool.and_eq_true,Option.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m,f⟩,p⟩
    exact ⟨fun _ _ h => m _ h, fun _ _ h => f _ h, fun _ _ h => p _ h⟩
  · intro h
    exact ⟨⟨fun ⟨_,_⟩ => h.mapped _ _,fun ⟨_,_⟩ => h.formula _ _⟩,fun ⟨_,_⟩ => h.product _ _⟩

theorem check_congr (sc : ρ.storage.scale op.asset = τ.storage.scale op.asset)
    (cells : ∀ state key, ρ.storage.amountAt t t.address state key i =
      τ.storage.amountAt t t.address state key i)
    (obs : ∀ label, ρ.storage.observed t t.address label i =
      τ.storage.observed t t.address label i) :
    check ρ t b i op = check τ t b i op := by
  simp only [check,AmountRead.evaluate_congr cells obs,AmountFormula.evaluate_congr sc cells obs,
    AmountLocal.evaluate_congr sc cells obs]

end SoraSwap.AmountBinding
