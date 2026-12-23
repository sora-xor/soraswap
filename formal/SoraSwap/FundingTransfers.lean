/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingAdmission
import SoraSwap.Flows

/-!
Two adjacent transfers of equal principal have the exact funding
requirement and closing amount of a direct transfer. This includes
aliased roles and self-transfers. Admission and gross volume can differ.
-/
namespace SoraSwap.FundingTransfers
open FundingPlan (Flow total join empty close)
open FundingLedger (change required amount book Funded Cell)
open Ledger (Op Asset State)
variable {n : Nat} {s : State n} {a b : Asset} {i j k : Fin n} {x y : Nat}

theorem through (a : Asset) (i j k : Fin n) (x : Nat) (c : Cell n) :
    join (change c ⟨a,.transfer i j x⟩) (change c ⟨a,.transfer j k x⟩) =
      change c ⟨a,.transfer i k x⟩ := by
  cases c with
  | supply coin =>
    by_cases h : coin = a <;> simp [change,join,Ledger.issued,Ledger.destroyed,h,empty]
  | balance coin who =>
    by_cases h : coin = a <;> by_cases mid : who = j <;>
      simp [change,join,Ledger.debit,Ledger.credit,h,mid,empty]

theorem two (a : Asset) (i j k : Fin n) (x : Nat) (c : Cell n) :
    total (change c) [⟨a,.transfer i j x⟩,⟨a,.transfer j k x⟩] =
      change c ⟨a,.transfer i k x⟩ := by
  rw [total,FundingLedger.single,through]

theorem route (a b : Asset) (i j k : Fin n) (x y : Nat) (c : Cell n) :
    total (change c) (Flows.route a b i j k x y) =
      join (change c ⟨a,.transfer i k x⟩) (change c ⟨b,.transfer k i y⟩) := by
  let first : List (Op n) := [⟨a,.transfer i j x⟩,⟨a,.transfer j k x⟩]
  let last : List (Op n) := [⟨b,.transfer k j y⟩,⟨b,.transfer j i y⟩]
  change total _ (first ++ last) = _
  rw [FundingPlan.append,two,two]

def atKey (a : Asset) (i : Fin n) (x : Nat) (c : Cell n) :=
  if c = .balance a i then x else 0

theorem pair (distinct : a ≠ b) (i k : Fin n) (x y : Nat) (c : Cell n) :
    join (change c ⟨a,.transfer i k x⟩) (change c ⟨b,.transfer k i y⟩) =
      ⟨atKey a i x c + atKey b k y c,atKey a k x c + atKey b i y c⟩ := by
  cases c with
  | supply coin =>
    by_cases h : coin = a <;> by_cases g : coin = b <;>
      simp [change,join,Ledger.issued,Ledger.destroyed,h,g,empty,atKey]
  | balance coin who =>
    by_cases h : coin = a
    · subst coin
      simp [change,join,Ledger.debit,Ledger.credit,distinct,empty,atKey]
    · by_cases g : coin = b <;>
        simp [change,join,Ledger.debit,Ledger.credit,h,g,empty,atKey,Ne.symm distinct]

theorem transfer_only {xs : List (Op n)}
    (moves : ∀ o ∈ xs, ∃ i j q, o.action = .transfer i j q) (s : State n) :
    (book s xs).policy = s.policy ∧ (book s xs).supply = s.supply := by
  induction xs with
  | nil => simp [FundingLedger.empty]
  | cons o xs ih =>
    obtain ⟨i,j,q,moved⟩ := moves o (.head _)
    obtain ⟨policy,supply⟩ := ih (fun a hit => moves a (.tail _ hit))
    have same : FundingLedger.advance s.policy o = s.policy := by
      funext a
      simp [FundingLedger.advance,moved,Ledger.nextPolicy]
    refine ⟨?_,?_⟩
    · simp only [book,List.foldl_cons,same]; exact policy
    · funext a
      have no : change (.supply a) o = empty := by
        simp [change,moved,Ledger.issued,Ledger.destroyed,empty]
      have eq : (book s (o :: xs)).supply a = (book s xs).supply a := by
        simp [book,total,no,join,close,empty]
      rw [eq,supply]

end SoraSwap.FundingTransfers
