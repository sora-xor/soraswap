/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingPlan
import SoraSwap.Ledger

/-!
Compute a funding requirement independently for each balance and supply.
The finite check visits only possible debits. The resulting equalities
also describe cells that were never touched.
-/
namespace SoraSwap.FundingLedger

open Ledger (State Op Asset Action Admit Policy)
open FundingPlan (Flow total join close)
variable {n : Nat}

inductive Cell (n : Nat) where
  | balance (asset : Asset) (i : Fin n)
  | supply (asset : Asset)
  deriving DecidableEq

def amount (s : State n) : Cell n → Nat
  | .balance a i => s.balance a i
  | .supply a => s.supply a

def change (c : Cell n) (o : Op n) : Flow :=
  match c with
  | .balance a i =>
    if a = o.asset then ⟨Ledger.debit i o.action,Ledger.credit i o.action⟩ else FundingPlan.empty
  | .supply a =>
    if a = o.asset then ⟨Ledger.destroyed o.action,Ledger.issued o.action⟩ else FundingPlan.empty

def required (xs : List (Op n)) (c : Cell n) := (total (change c) xs).need

def Funded (s : State n) (xs : List (Op n)) :=
  ∀ c, required xs c ≤ amount s c

def debits (o : Op n) : List (Cell n) :=
  match o.action with
  | .transfer src _ _ => [.balance o.asset src]
  | .burn src _ => [.balance o.asset src,.supply o.asset]
  | _ => []

def check (s : State n) (xs : List (Op n)) :=
  (xs.flatMap debits).all fun c => decide (required xs c ≤ amount s c)

def advance (p : Asset → Policy) (o : Op n) (a : Asset) :=
  if a = o.asset then Ledger.nextPolicy (p a) o.action else p a

def book (s : State n) (xs : List (Op n)) : State n where
  policy := xs.foldl advance s.policy
  supply a := close (total (change (.supply a)) xs) (s.supply a)
  balance a i := close (total (change (.balance a i)) xs) (s.balance a i)

variable {c : Cell n} {o : Op n} {s t : State n} {xs ys : List (Op n)}

theorem absent (miss : c ∉ debits o) : (change c o).need = 0 := by
  cases o with
  | mk a act =>
    cases c <;> cases act <;> simp [change,debits,Ledger.debit,Ledger.destroyed,FundingPlan.empty] at *
    all_goals split <;> simp_all

theorem untouched (miss : c ∉ xs.flatMap debits) : required xs c = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at miss
    have rest := ih miss.2
    unfold required at *
    simp [total,join,absent miss.1,rest]

theorem check_iff : check s xs = true ↔ Funded s xs := by
  simp only [check,List.all_eq_true,decide_eq_true_eq,Funded]
  exact ⟨fun ok c => by
    by_cases hit : c ∈ xs.flatMap debits
    · exact ok c hit
    · rw [untouched hit]; exact Nat.zero_le _,
    fun ok c _ => ok c⟩

theorem prefixes : Funded s xs ↔
    ∀ c, FundingPlan.Prefixes (change c) (amount s c) xs :=
  forall_congr' fun _ => FundingPlan.prefixes

theorem refused : check s xs = false ↔
    ∃ c ∈ xs.flatMap debits, ∃ l o r, xs = l ++ o :: r ∧
      amount s c + FundingPlan.received (change c) l <
        FundingPlan.paid (change c) l + (change c o).need := by
  rw [Bool.eq_false_iff,ne_eq,check_iff,Funded,Classical.not_forall]
  constructor
  · rintro ⟨c,no⟩
    have hit : c ∈ xs.flatMap debits := by
      apply Classical.byContradiction
      intro miss
      exact no (by rw [untouched miss]; exact Nat.zero_le _)
    exact ⟨c,hit,FundingPlan.shortfall.mp (Nat.lt_of_not_ge no)⟩
  · rintro ⟨c,_,bad⟩
    exact ⟨c,Nat.not_le.mpr (FundingPlan.shortfall.mpr bad)⟩

theorem tight (pos : 0 < required xs c) :
    ∃ l o r, xs = l ++ o :: r ∧
      FundingPlan.paid (change c) l + (change c o).need =
        required xs c + FundingPlan.received (change c) l :=
  FundingPlan.tight pos

theorem result (s : State n) (xs : List (Op n)) (c : Cell n) :
    amount (book s xs) c = close (total (change c) xs) (amount s c) := by
  cases c <;> rfl

theorem equation (ok : Funded s xs) (c : Cell n) :
    amount (book s xs) c + FundingPlan.paid (change c) xs =
      amount s c + FundingPlan.received (change c) xs := by
  rw [result]
  exact FundingPlan.equation (ok c)

theorem split : Funded s (xs ++ ys) ↔ Funded s xs ∧ Funded (book s xs) ys := by
  simp only [Funded,required,FundingPlan.split,result,forall_and]

theorem empty (s : State n) : book s [] = s := by
  simp [book,total,close,FundingPlan.empty]

theorem single (o : Op n) (c : Cell n) : total (change c) [o] = change c o := by
  simp [total,join,FundingPlan.empty]

theorem append (ok : Funded s (xs ++ ys)) : book s (xs ++ ys) = book (book s xs) ys := by
  have settled (c : Cell n) : amount (book s (xs ++ ys)) c = amount (book (book s xs) ys) c := by
    have enough := ok c
    rw [required,FundingPlan.append] at enough
    rw [result,result,result,FundingPlan.append,FundingPlan.settle enough]
  have supply : (book s (xs ++ ys)).supply = (book (book s xs) ys).supply :=
    funext fun a => settled (.supply a)
  have balance : (book s (xs ++ ys)).balance = (book (book s xs) ys).balance :=
    funext fun a => funext fun i => settled (.balance a i)
  simp only [book,List.foldl_append] at *
  rw [supply,balance]

end SoraSwap.FundingLedger
