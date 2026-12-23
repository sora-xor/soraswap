/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueBudget

/-! Serialize the actual payment suffixes, preserving row order and
each row's original authorization proof. A successful fee publication
contains only transfers and burns. -/
namespace SoraSwap.QueueReplay

open QueueMixed (Batch Entry)
open FeeLedger (Layout ops)
open SigningFiles (Bytes)
open Ledger (Op issued run)
open LedgerScale (Aligned Safe Budget gross checked)
open SponsorTrace (replay)

variable {n : Nat}

def instructions : Entry n → List (Op n)
  | .direct x => ops x.layout none x.actual
  | .program _ x => ops x.host.layout none x.actual

def trace (xs : List (Entry n)) := xs.flatMap instructions

variable {l : Layout n} {ps : List Bytes} {s : QueueStore.Store} {b c : SponsorPayment.Store n}
  {xs : List (Entry n)} {sc : Ledger.Asset → Nat}

theorem reconstruct (ok : Batch l ps s b xs c) : run replay b.ledger (trace xs) = some c.ledger := by
  induction ok with
  | nil => rfl
  | cons step _ ih =>
    rw [trace,List.flatMap_cons]
    cases step with
    | direct paid => exact SponsorTrace.append paid.movement ih
    | program _ verified => exact SponsorTrace.append verified.paid.movement ih

theorem payment {bill : FeeLimits.Bill} {o : Op n} (mem : o ∈ ops l none bill) :
    issued o.action = 0 := by
  simp only [ops,List.nil_append,List.mem_append] at mem
  split at mem <;> split at mem <;> simp at mem <;> rcases mem with rfl | rfl <;> rfl

theorem noMint {o : Op n} (mem : o ∈ trace xs) : issued o.action = 0 := by
  obtain ⟨e,_,included⟩ := List.mem_flatMap.mp mem
  cases e <;> simp only [instructions] at included <;> exact payment included

theorem clean (xs : List (Entry n)) (a : Ledger.Asset) : gross a (trace xs) = 0 := by
  have all := fun o => @noMint n xs o
  generalize trace xs = os at all ⊢
  induction os with
  | nil => rfl
  | cons op ops ih =>
    rw [gross,all op (by simp),ih (fun y mem => all y (by simp [mem]))]
    simp

theorem scale (ok : Batch l ps s b xs c) (safe : Safe sc b.ledger)
    (aligned : ∀ o ∈ trace xs, Aligned sc o) :
    run (checked sc replay) b.ledger (trace xs) = some c.ledger ∧ Safe sc c.ledger := by
  have budget : Budget sc b.ledger (trace xs) := by
    refine ⟨aligned,fun a => ?_⟩
    rw [clean,Nat.add_zero]
    exact safe.capacity a
  rw [LedgerScale.same_run safe budget]
  exact ⟨reconstruct ok,(LedgerScale.batch safe budget (reconstruct ok)).1⟩

end SoraSwap.QueueReplay
