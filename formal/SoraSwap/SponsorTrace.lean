/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorCycle
import SoraSwap.LedgerScale

/-! Reconstruct the ordered ledger effects only after the posting
proof for every entry. Authorization may differ between entries.
The reconstruction cannot authorize a new transaction. -/
namespace SoraSwap.SponsorTrace

open SigningFiles (Bytes)
open SponsorPayment (Store)
open SponsorCycle (Entry History Step)
open Ledger (Op State Admit run issued)
open LedgerScale (Aligned Safe Budget gross checked)

variable {n : Nat}

def instructions : Entry n → List (Op n)
  | .vault h c => [SponsorMandate.op h c]
  | .fee x => FeeLedger.ops x.host.layout none x.actual

def trace (xs : List (Entry n)) := xs.flatMap instructions

def replay : Admit n := fun _ _ => true

variable {l : FeeLedger.Layout n} {ps : List Bytes} {s u : Store n} {x : Entry n}
  {xs : List (Entry n)} {sc : Ledger.Asset → Nat}

theorem append {auth : Admit n} {before mid after : State n} {left right : List (Op n)}
    (first : run auth before left = some mid) (more : run replay mid right = some after) :
    run replay before (left ++ right) = some after := by
  induction left generalizing before with
  | nil => cases first; exact more
  | cons op rest ih =>
    obtain ⟨next,move,tail⟩ := Option.bind_eq_some_iff.mp first
    have grant := (Ledger.exact_step move).1
    have same : Ledger.step replay before op = some next := by
      unfold Ledger.step at move ⊢
      rw [grant] at move
      exact move
    rw [List.cons_append,run,same]
    exact ih tail

theorem reconstruct (ok : History l ps s xs u) :
    run replay s.ledger (trace xs) = some u.ledger := by
  induction ok with
  | nil => rfl
  | cons h _ ih =>
    rw [trace,List.flatMap_cons]
    cases h with
    | vault _ _ posted =>
      exact append (show run _ _ [_] = _ by rw [run,posted.movement]; rfl) ih
    | fee paid => exact append paid.paid.movement ih

theorem noMint {o : Op n} (mem : o ∈ trace xs) : issued o.action = 0 := by
  obtain ⟨e,_,member⟩ := List.mem_flatMap.mp mem
  cases e with
  | vault h c =>
    simp [instructions] at member
    rw [member]; rfl
  | fee x =>
    simp only [instructions,FeeLedger.ops,List.nil_append,List.mem_append] at member
    split at member <;> split at member <;> simp at member <;> rcases member with rfl | rfl <;> rfl

theorem clean (xs : List (Entry n)) (a : Ledger.Asset) : gross a (trace xs) = 0 := by
  have all := fun o => @noMint n xs o
  generalize trace xs = ops at all ⊢
  induction ops with
  | nil => rfl
  | cons o os ih =>
    rw [gross,all o (by simp),ih (fun y mem => all y (by simp [mem]))]
    simp

theorem scale (ok : History l ps s xs u) (safe : Safe sc s.ledger)
    (aligned : ∀ o ∈ trace xs, Aligned sc o) :
    run (checked sc replay) s.ledger (trace xs) = some u.ledger ∧ Safe sc u.ledger := by
  have budget : Budget sc s.ledger (trace xs) := by
    refine ⟨aligned,fun a => ?_⟩
    rw [clean,Nat.add_zero]
    exact safe.capacity a
  rw [LedgerScale.same_run safe budget]
  exact ⟨reconstruct ok,(LedgerScale.batch safe budget (reconstruct ok)).1⟩

end SoraSwap.SponsorTrace
