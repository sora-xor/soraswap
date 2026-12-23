/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeSchedule

/-! Final Network rejection reservation. The pending terminal is the
same empty Network terminal that was initially reserved. Carrier
selection, lifecycle presence and input ordinal are all part of origin.
Byte counts are complete canonical frame lengths. -/
namespace SoraSwap.RejectionBudget

open FeeSchedule (max64)

def portable := 16 * 1024

structure Origin where
  index : Nat
  c10 : Bool
  lifecycle : Bool
  deriving DecidableEq

structure Budget where
  maxRow : Nat
  maxTotal : Nat
  prior : Nat
  later : Nat
  ceiling : Nat

structure Sizes where
  actual : Nat
  fallback : Nat
  receipt : Nat

inductive Choice where
  | full | shortened
  deriving DecidableEq

def fits (b : Budget) (bytes : Nat) :=
  decide (bytes ≤ b.maxRow ∧ b.prior + bytes ≤ max64 ∧
    b.prior + bytes + b.later ≤ max64 ∧ b.prior + bytes + b.later ≤ b.maxTotal)

def select (network rejected same clean lifecycle : Bool) (b : Budget) (z : Sizes) :
    Option Choice :=
  if !network || !rejected || !same || !clean then none
  else if fits b z.actual then some .full
  else if z.receipt ≤ portable ∧ (lifecycle = false ∨ z.fallback ≤ b.ceiling) ∧
      fits b z.fallback then some .shortened
  else none

def size (z : Sizes) : Choice → Nat
  | .full => z.actual
  | .shortened => z.fallback

inductive Detail where
  | original (message : String)
  | omitted
  deriving DecidableEq

structure Output (α : Type) where
  origin : Origin
  detail : Detail
  receipt : Option α
  bytes : Nat
  count : Nat
  deriving DecidableEq

structure Reservation where
  source : Origin
  budget : Budget
  count : Nat
  clean : Bool
  boundedDiagnostic : Bool

def finish {α : Type} (r : Reservation) (o : Origin) (z : Sizes) (reason : String)
    (receipt : Option α) : Option (Output α) := do
  let c ← select true true (r.source == o) r.clean r.source.lifecycle r.budget z
  if (c = .full ∨ r.boundedDiagnostic) ∧ r.count+1 < 2^32 then
    return ⟨o,if c = .full then .original reason else .omitted,receipt,
      r.budget.prior + size z c,r.count+1⟩
  else none

variable {net reject same clean life : Bool} {b : Budget} {z : Sizes} {c : Choice}
  {α : Type} {r : Reservation} {o : Origin} {reason : String} {fee : Option α} {out : Output α}

theorem exact : select net reject same clean life b z = some c ↔
    net ∧ reject ∧ same ∧ clean ∧
    ((c = .full ∧ fits b z.actual) ∨
     (c = .shortened ∧ fits b z.actual = false ∧ z.receipt ≤ portable ∧
        (life = false ∨ z.fallback ≤ b.ceiling) ∧ fits b z.fallback)) := by
  unfold select
  split <;> simp_all <;> grind

theorem retained (ok : select net reject same clean life b z = some c) :
    size z c ≤ b.maxRow ∧ b.prior + size z c + b.later ≤ b.maxTotal ∧
    b.prior + size z c + b.later ≤ max64 := by
  rcases (exact.mp ok).2.2.2.2 with ⟨rfl,h⟩ | ⟨rfl,_,_,_,h⟩ <;>
    simp [size,fits] at h ⊢ <;> grind

theorem receipt (ok : finish r o z reason fee = some out) :
    r.source = o ∧ r.clean ∧ out.origin = o ∧ out.receipt = fee ∧
    out.count = r.count + 1 ∧ out.count < 2^32 ∧
    out.bytes + r.budget.later ≤ r.budget.maxTotal ∧
    out.bytes + r.budget.later ≤ max64 ∧
    ((out.detail = .original reason ∧ fits r.budget z.actual ∧
       out.bytes = r.budget.prior + z.actual) ∨
     (out.detail = .omitted ∧ fits r.budget z.actual = false ∧ z.receipt ≤ portable ∧
       out.bytes = r.budget.prior + z.fallback)) := by
  obtain ⟨k,chosen,done⟩ := Option.bind_eq_some_iff.mp ok
  split at done
  · rename_i good
    cases done
    obtain ⟨_,_,id,empty,h⟩ := exact.mp chosen
    have le := retained chosen
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h,small,_⟩ <;>
      simp [size] at le ⊢ <;> grind
  · contradiction

theorem refused (bad : r.source ≠ o ∨ r.clean = false ∨ 2^32 ≤ r.count + 1 ∨
    (fits r.budget z.actual = false ∧
      (portable < z.receipt ∨ fits r.budget z.fallback = false))) :
    finish r o z reason fee = none := by
  cases h : finish r o z reason fee with
  | none => rfl
  | some out =>
    obtain ⟨id,empty,_,_,_,small,_,_,_⟩ := receipt h
    obtain ⟨k,chosen,_⟩ := Option.bind_eq_some_iff.mp h
    have yes := exact.mp chosen
    grind

theorem omitted {z' : Sizes} (tooBig : fits r.budget z.actual = false)
    (also : fits r.budget z'.actual = false) (length : z.fallback = z'.fallback)
    (bytes : z.receipt = z'.receipt) (x y : String) :
    finish r o z x fee = finish r o z' y fee := by
  simp [finish,select,tooBig,also,length,bytes]
  split
  · rfl
  · split <;> simp [size,length]

end SoraSwap.RejectionBudget
