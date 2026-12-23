/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeLedger

/-! Aggregate losses over all balance partitions of one authority,
including transfers to that same authority as treasury or gas receiver. -/
namespace SoraSwap.FeeOwner

open SigningFiles (Bytes)
open Ledger (State run Admit Backed)
open FeeLedger (Layout Owned Storage ops storage paid received)
open ManifestFees (Canonical Charge total)
open FeeLimits (Bill charges part allowed)

variable {n : Nat}

def sum (l : Layout n) (who : Bytes) (f : Fin n → Nat) :=
  ((List.finRange n).map fun i => if l.owner i = who then f i else 0).sum

def credit (l : Layout n) (who : Bytes) (p : Option Storage) (b : Bill) (a : Bytes) :=
  (if l.owner l.treasury = who then storage p a else 0) +
  (if l.owner l.receiver = who then part b.gasAsset a b.gasAmount else 0)

def balance (l : Layout n) (who : Bytes) (s : State n) (a : Bytes) :=
  sum l who (s.balance (l.index a))

variable {l : Layout n} {who : Bytes} {b : Bill} {p : Option Storage}
  {s t : State n} {auth : Admit n} {ls : List Charge}

theorem plus (l : Layout n) (who : Bytes) (f g : Fin n → Nat) :
    sum l who (fun i => f i + g i) = sum l who f + sum l who g := by
  unfold sum
  induction List.finRange n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    split <;> omega

theorem one (l : Layout n) (who : Bytes) (k : Fin n) (q : Nat) :
    sum l who (fun i => if i = k then q else 0) = if l.owner k = who then q else 0 := by
  have distinct (m : Nat) : (List.finRange m).Nodup := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.finRange_succ,List.nodup_cons]
      exact ⟨by simp [Fin.succ_ne_zero],List.pairwise_map.mpr (ih.imp (by simp))⟩
  have h := Ledger.sum_change (fun i => if l.owner i = who then
       (if i = k then q else 0) else 0) (fun _ => 0) k
       (fun j away => by simp [away]) _ (distinct n) (List.mem_finRange k)
  have z : ((List.finRange n).map fun _ => (0 : Nat)).sum = 0 := by
    induction List.finRange n with
    | nil => rfl
    | cons i rest ih => simp [ih]
  simpa [sum,z] using h

theorem debits (owned : Owned l who p) (a : Bytes) (b : Bill) :
    sum l who (paid l p b a) = storage p a + total a (charges b) := by
  obtain ⟨pin,gas,root⟩ := owned
  unfold paid
  rw [plus,plus,one,one,one,FeeLimits.gross]
  cases p <;> simp_all [storage,Nat.add_assoc]

theorem credits (l : Layout n) (who : Bytes) (p : Option Storage) (b : Bill) (a : Bytes) :
    sum l who (received l p b a) = credit l who p b a := by
  unfold received credit
  rw [plus,one,one]

theorem net (ok : run auth s (ops l p b) = some t) (owned : Owned l who p) (a : Bytes) :
    balance l who t a + (storage p a + total a (charges b)) =
      balance l who s a + credit l who p b a := by
  rw [← debits owned,← credits]
  unfold balance
  rw [← plus,← plus]
  exact congrArg (sum l who) (funext fun i => (FeeLedger.accounting ok a i).1)

structure Effects (l : Layout n) (who : Bytes) (p : Option Storage) (b : Bill)
    (ls : List Charge) (s t : State n) : Prop where
  backed : Backed s → Backed t
  gross : ∀ a, sum l who (paid l p b a) = storage p a + total a (charges b)
  limit : ∀ a, sum l who (paid l p b a) ≤ storage p a + total a ls
  exact : ∀ a, balance l who t a + (storage p a + total a (charges b)) =
    balance l who s a + credit l who p b a
  loss : ∀ a, balance l who s a ≤ balance l who t a + storage p a + total a ls
  other : ∀ i, l.owner i ≠ who → ∀ a,
    t.balance (l.index a) i = s.balance (l.index a) i + received l p b a i
  supply : ∀ a, t.supply (l.index a) + part b.nexusAsset a b.nexusAmount = s.supply (l.index a)

theorem effects (ok : run auth s (ops l p b) = some t) (owned : Owned l who p)
    (canonical : Canonical ls) (pass : allowed ls b = true) :
    Effects l who p b ls s t := by
  refine ⟨FeeLedger.backed ok,fun a => debits owned a b,?_,net ok owned,?_,
    fun _ h => FeeLedger.other_owner ok owned h,fun a => (FeeLedger.accounting ok a l.gasPayer).2⟩
  · intro a
    rw [debits owned]
    exact Nat.add_le_add_left (FeeLimits.bounded canonical pass a) _
  · intro a
    have h := net ok owned a
    have le := FeeLimits.bounded canonical pass a
    omega

end SoraSwap.FeeOwner
