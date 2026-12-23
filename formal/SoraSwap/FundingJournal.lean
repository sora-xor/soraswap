/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FundingCausality
import SoraSwap.FundingAdmission

/-! Keep authorization local to each batch. Compose their balance and
supply accounts on the exact intermediate ledger across different grants. -/
namespace SoraSwap.FundingJournal
open Ledger (State Op Admit run commit Backed)
open FundingLedger (Cell amount change book Funded required)
open FundingCausality (Covered covers draw)
open FundingUnits (Place Assigned valid credit debit)
open FundingPlan (paid received)

variable {n : Nat} {s t u : State n} {auth : Admit n} {xs ys : List (Op n)}
    {x y : Place} {c : Cell n} {i k j h : Nat}

def All (s : State n) (xs : List (Op n)) :=
  ∀ c, Covered (change c) (amount s c) xs

theorem available : All s xs ↔ Funded s xs :=
  forall_congr' fun _ => covers

theorem admission :
    run auth s xs = some t ↔ All s xs ∧ FundingAdmission.permits auth s xs ∧ t = book s xs := by
  rw [available,FundingAdmission.run_iff]

theorem refused {op : Op n} (hit : xs[i]? = some op) (bound : k < (change c op).need)
    (missing : draw (change c) (amount s c) xs i k = none) :
    run auth s xs = none ∧ commit auth s xs = s := by
  apply FundingAdmission.denied
  intro funded
  obtain ⟨x,ok⟩ := available.mpr funded c i op hit k bound
  rw [missing] at ok
  contradiction

structure Journal (s t : State n) (xs : List (Op n)) : Prop where
  enough : All s xs
  closed : t = book s xs
  backing : Backed s → Backed t

theorem empty (s : State n) : Journal s s [] :=
  ⟨available.mpr fun _ => Nat.zero_le _,(FundingLedger.empty s).symm,id⟩

theorem executed (ok : run auth s xs = some t) : Journal s t xs :=
  ⟨(admission.mp ok).1,(admission.mp ok).2.2,fun h => by
    simpa only [commit,ok,Option.getD_some] using Ledger.batch_preserves auth xs h⟩

theorem append (first : Journal s t xs) (next : Journal t u ys) :
    Journal s u (xs ++ ys) := by
  have enough : Funded s (xs ++ ys) := FundingLedger.split.mpr
    ⟨available.mp first.enough,first.closed ▸ available.mp next.enough⟩
  exact ⟨available.mpr enough,by rw [FundingLedger.append enough,← first.closed,next.closed],
    next.backing ∘ first.backing⟩

theorem Journal.balance (j : Journal s t xs) (c : Cell n) :
    amount t c + paid (change c) xs = amount s c + received (change c) xs := by
  rw [j.closed]
  exact FundingLedger.equation (available.mp j.enough) c

def Flow (s t : State n) (xs : List (Op n)) (c : Cell n) (x y : Place) :=
  Assigned (change c) (amount s c) (amount t c) xs x y

theorem origin (hist : Journal s t xs) (ok : valid (debit (change c)) xs (amount t c) y) :
    ∃ x, Flow s t xs c x y :=
  FundingUnits.funded (hist.balance c) ok

theorem destination (hist : Journal s t xs) (ok : valid (credit (change c)) xs (amount s c) x) :
    ∃ y, Flow s t xs c x y :=
  FundingUnits.used (hist.balance c) ok

theorem earlier (hist : Journal s t xs) (edge : Flow s t xs c (.row j h) (.row i k)) :
    j < i :=
  FundingCausality.strict ((FundingCausality.exact (hist.enough c)).mpr edge)

/-- A debit already posted cannot change its funding attribution when
another batch succeeds, even if the new action transfers back to the sender. -/
theorem preserved (first : Journal s t xs) (next : Journal t u ys)
    (paidOut : Flow s t xs c x (.row i k)) :
    Flow s u (xs ++ ys) c x (.row i k) :=
  (FundingCausality.exact ((append first next).enough c)).mp
    (FundingCausality.stable ((FundingCausality.exact (first.enough c)).mpr paidOut))

end SoraSwap.FundingJournal
