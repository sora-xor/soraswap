/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceWrite

/-!
Reconstruct a named argument from an approved ticket and the checked
readers at a particular operation index. A price or product amount not
covered by any reader is distinguished from a failed read.
-/
namespace SoraSwap.CodeReadback
open AssetBinding (Binding)
open AssetOperands (Operand fields reference)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open LedgerScale (amount)

variable {n : Nat} {ρ : Resolution n} {t : Ticket} {i : Nat} {b : Binding} {o : Ledger.Op n}

def missing (t : Ticket) (b : Binding) :=
  reference t.signature b "amount" = none ∧ AmountRead.select b = none ∧
  AmountFormula.select b = none ∧ AmountLocal.select b = none

def read (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (a : Ledger.Asset)
    (slot : String) : Option (Operand n) :=
  if slot = "amount" then (SourceWrite.quantity ρ t i b a).map Operand.quantity
  else SourceWrite.principal ρ t i b slot

structure Aligned (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (o : Ledger.Op n) : Prop where
  matched : AssetOperands.Matched ρ t b o
  principal : AssetPrincipal.Bound ρ t b i o
  amounts : AmountBinding.Bound ρ t b i o

theorem measured (ok : Aligned ρ t b i o)
    (mem : ("amount",Operand.quantity (amount o.action)) ∈ fields o) :
    SourceWrite.quantity ρ t i b o.asset = some (amount o.action) ∨ missing t b := by
  unfold SourceWrite.quantity
  cases h : reference t.signature b "amount" with
  | some k =>
    obtain ⟨_,text,hit,means⟩ := ok.matched.parameters _ _ mem k (AssetOperands.reference_iff.mp h)
    left
    simpa only [hit,Option.bind_eq_bind,Option.bind_some] using means.1
  | none =>
    cases r : AmountRead.select b with
    | some p => exact .inl (ok.amounts.mapped _ _ r).2
    | none =>
      cases f : AmountFormula.select b with
      | some p => exact .inl (ok.amounts.formula _ _ f)
      | none =>
        cases l : AmountLocal.select b with
        | some p => exact .inl (ok.amounts.product _ _ l)
        | none => exact .inr ⟨h,r,f,l⟩

theorem field {slot : String} {v : Operand n} (mem : (slot,v) ∈ fields o) :
    (slot = "amount" ∧ v = .quantity (amount o.action)) ∨
    (slot ≠ "amount" ∧ v.kind ≠ .quantity) := by
  rcases o with ⟨a,op⟩
  cases op <;> simp [fields] at mem
  · obtain ⟨rfl,rfl⟩ := mem
    simp [Operand.kind]
  · rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [Operand.kind,amount]
  all_goals rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [Operand.kind,amount]

def Separate (t : Ticket) (b : Binding) (slot : String) :=
  slot = "amount" ∧ missing t b

theorem resolved {slot : String} {v : Operand n} (ok : Aligned ρ t b i o)
    (mem : (slot,v) ∈ fields o) :
    read ρ t b i o.asset slot = some v ∨
      (Separate t b slot ∧ v = .quantity (amount o.action)) := by
  rcases field mem with ⟨rfl,rfl⟩ | ⟨other,kind⟩
  · rcases measured ok mem with hit | no
    · exact .inl (by simp [read,hit])
    · exact .inr ⟨⟨rfl,no⟩,rfl⟩
  · exact .inl (by simpa [read,other] using SourceWrite.resolves ok.principal mem kind)

theorem unresolved {slot : String} (h : Separate t b slot) :
    read ρ t b i o.asset slot = none := by
  obtain ⟨rfl,a,b,c,d⟩ := h
  simp [read,SourceWrite.quantity,a,b,c,d]

theorem exact {slot : String} {v : Operand n} (ok : Aligned ρ t b i o)
    (mem : (slot,v) ∈ fields o) :
    read ρ t b i o.asset slot = none ↔ Separate t b slot := by
  refine ⟨fun miss => ?_,unresolved⟩
  rcases resolved ok mem with hit | other
  · rw [miss] at hit
    contradiction
  · exact other.1

end SoraSwap.CodeReadback
