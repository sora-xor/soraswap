/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MarginExecution

/-! One global namespace of account keys, shared across the registered
markets. Optional penalty and approval records preserve storage presence. -/
namespace SoraSwap.CodeMarginBook
open MarginExecution (Account Config State)
open Markets.Margin (S)

structure Book (n m k : Nat) where
  ledger : Ledger.State n
  markets : Fin k → Option (Config n)
  rates : Fin k → Option Nat
  row : Fin m → Option (Account n)
  stored : Fin m → Bool
  linked : Fin m → Option (Fin k)

variable {n m k : Nat}

def Book.rate (b : Book n m k) (i : Fin k) := (b.rates i).getD (500*S)

def Book.approved (b : Book n m k) (j : Fin m) :=
  (b.row j).any fun x => b.stored j || decide (0 < x.approval)

def Book.localState (b : Book n m k) (i : Fin k) : State n m :=
  ⟨b.ledger,b.rate i,fun j => if b.linked j = some i then b.row j else none⟩

def single (c : Config n) (s : State n m) (configured : Bool)
    (stored : Fin m → Bool) : Book n m 1 :=
  ⟨s.ledger,fun _ => some c,
   fun _ => if configured || s.penalty != 500*S then some s.penalty else none,
   s.account,fun j => (s.account j).any fun x => stored j || decide (0 < x.approval),
   fun j => (s.account j).map fun _ => 0⟩

theorem project (c : Config n) (s : State n m) (configured : Bool) (stored : Fin m → Bool) :
    (single c s configured stored).localState 0 = s := by
  have rate : (single c s configured stored).rate 0 = s.penalty := by
    by_cases same : s.penalty = 500*S
    · cases configured <;> simp [Book.rate,single,same]
    · simp [Book.rate,single,same]
  have rows : ((single c s configured stored).localState 0).account = s.account := by
    funext j
    cases h : s.account j <;> simp [Book.localState,single,h]
  change State.mk s.ledger ((single c s configured stored).rate 0)
    ((single c s configured stored).localState 0).account = s
  rw [rate,rows]

end SoraSwap.CodeMarginBook
