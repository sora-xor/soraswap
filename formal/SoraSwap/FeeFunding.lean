/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeLedger
import SoraSwap.FeeSchedule

/-! Authority funding at a single snapshot. Group by exact asset and
scoped balance. Checking the same bucket twice is idempotent. This
projects acceptance and omits the order of diagnostic errors. -/
namespace SoraSwap.FeeFunding

open SigningFiles (Bytes)
open ManifestFees (Kind Charge Canonical Within)
open FeeDecimal (fits Fits)
open FeeLedger (Layout Storage paid storage ops)
open Ledger (State Admit run)
open FeeLimits (Bill part)

variable {n : Nat}

def slot (l : Layout n) : Kind → Fin n
  | .nexus => l.nexusPayer
  | .pipelineGas => l.gasPayer

def bucket (l : Layout n) (a : Bytes) (i : Fin n) : List Charge → Nat
  | [] => 0
  | x :: xs =>
    (if slot l x.kind = i then part x.asset a x.amount else 0) + bucket l a i xs

def available (balance reserved : Nat) : Option Nat :=
  if reserved = 0 then some balance
  else if reserved ≤ balance ∧ fits (balance - reserved) then some (balance - reserved)
  else none

def funded (balance reserved need : Nat) :=
  fits need && (available balance reserved).any fun v => decide (need ≤ v)

abbrev Reserve (n : Nat) := Bytes → Fin n → Nat

def check (l : Layout n) (s : State n) (r : Reserve n) (ls : List Charge) :=
  ls.all fun x =>
    let i := slot l x.kind
    funded (s.balance (l.index x.asset) i) (r x.asset i) (bucket l x.asset i ls)

variable {l : Layout n} {s t : State n} {auth : Admit n} {r : Reserve n}
    {ls xs : List Charge} {a : Bytes} {i : Fin n} {b : Bill} {p : Option Storage}

theorem exact (balance reserved need : Nat) :
    funded balance reserved need = true ↔ Fits need ∧
    (reserved = 0 ∨ Fits (balance - reserved)) ∧ reserved + need ≤ balance := by
  by_cases z : reserved = 0
  · simp [funded,available,z,FeeDecimal.fits_iff]
  · simp [funded,available,z,FeeDecimal.fits_iff]
    split <;> simp_all [FeeDecimal.fits_iff] <;> grind

theorem witness (nonzero : 0 < bucket l a i ls) :
    ∃ x ∈ ls, x.asset = a ∧ slot l x.kind = i := by
  induction ls with
  | nil => simp [bucket] at nonzero
  | cons x xs ih =>
    by_cases tail : 0 < bucket l a i xs
    · obtain ⟨y,mem,h⟩ := ih tail
      exact ⟨y,List.mem_cons_of_mem _ mem,h⟩
    · refine ⟨x,List.mem_cons_self,?_⟩
      rw [bucket,part] at nonzero
      split at nonzero <;> grind

theorem enough (ok : check l s r ls = true) (positive : 0 < bucket l a i ls) :
    Fits (bucket l a i ls) ∧ r a i + bucket l a i ls ≤ s.balance (l.index a) i := by
  obtain ⟨x,mem,asset,account⟩ := witness positive
  obtain ⟨small,_,le⟩ := (exact ..).mp (List.all_eq_true.mp ok x mem)
  rw [asset,account] at small le
  exact ⟨small,le⟩

theorem follows (within : Within xs ls) (l : Layout n) (a : Bytes) (i : Fin n) :
    bucket l a i xs ≤ bucket l a i ls := by
  induction within with
  | nil => exact Nat.le_refl _
  | cons le _ ih =>
    simp only [bucket,part]
    split <;> grind

theorem reconcile (canonical : Canonical ls) (pass : FeeLimits.allowed ls b = true)
    (l : Layout n) (a : Bytes) (i : Fin n) :
    paid l none b a i = bucket l a i (FeeLimits.padded ls b) := by
  rw [FeeLimits.both] at pass
  rcases ManifestFees.shape canonical with rfl | ⟨⟨k,id,v⟩,rfl⟩ |
    ⟨⟨k,x,u⟩,⟨j,y,v⟩,rfl,h,g⟩
  · simp [FeeLimits.find] at pass
    simp [paid,storage,part,pass,FeeLimits.padded,bucket]
  · cases k <;> simp [FeeLimits.find,List.find?] at pass <;>
      simp [paid,storage,part,FeeLimits.padded,FeeLimits.actual,bucket,slot] <;> grind
  · dsimp at h g
    subst k j
    simp [FeeLimits.find,List.find?] at pass
    simp [paid,storage,part,FeeLimits.padded,FeeLimits.actual,bucket,slot] <;> grind

theorem spent (canonical : Canonical ls) (pass : FeeLimits.allowed ls b = true)
    (l : Layout n) (a : Bytes) (i : Fin n) : paid l none b a i ≤ bucket l a i ls := by
  rw [reconcile canonical pass]
  exact follows (FeeLimits.reconcile canonical pass a).1 l a i

theorem retained (canonical : Canonical ls) (pass : FeeLimits.allowed ls b = true)
    (ok : check l s r ls = true) (live : run auth s (ops l none b) = some t)
    (used : 0 < paid l none b a i) : r a i ≤ t.balance (l.index a) i := by
  have le := spent canonical pass l a i
  have h := (enough ok (Nat.lt_of_lt_of_le used le)).2
  have eq := (FeeLedger.accounting live a i).1
  omega

end SoraSwap.FeeFunding
