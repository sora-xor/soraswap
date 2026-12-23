/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveBatch
import SoraSwap.LedgerScale

/-!
A private transfer can never need additional supply capacity. For a
well-formed opening ledger the only extra condition imposed by checked
storage is divisibility by the tick of each asset actually sent.
-/
namespace SoraSwap.CodeMoveScale
open CodeMoveSpec
open CodeMoveImage (Bundle)
open CodePolicy (Loaded)
open Ledger (State Asset Admit)
open LedgerScale (tick Safe checked AtScale)
open CodeMoveLedger (step)

variable {n : Nat} {files : List Loaded} {h : Host} {c : Call n} {xs : List (Call n)}
  {sc : Asset → Nat} {auth : Admit n} {s t : State n}

def Aligned (sc : Asset → Nat) (h : Host) (c : Call n) :=
  outcome h c = .send → tick sc (selected h c) ∣ amount h c

theorem perps (sound : h.Sound) (kind : c.kind = .perps) (sc : Asset → Nat) :
    Aligned sc h c := by
  intro yes
  obtain ⟨pos,_,value,_⟩ := perps_send kind yes
  rw [sound _ _ pos value]
  exact Nat.dvd_trans (Nat.pow_dvd_pow _ (Nat.sub_le 28 _)) (Nat.dvd_mul_left ..)

theorem step_iff (safe : Safe sc s) :
    step (checked sc auth) h s c = some t ↔ step auth h s c = some t ∧ Aligned sc h c := by
  rw [step,step,Aligned]
  cases e : outcome h c with
  | skip | reject => simp
  | send =>
    have capacity := safe.capacity (selected h c)
    simp only [Ledger.step,checked,op,LedgerScale.amount,Ledger.issued,Nat.add_zero,capacity,
      Nat.dvd_iff_mod_eq_zero]
    simp [and_assoc,and_left_comm,and_comm]

theorem next (safe : Safe sc s) (ran : step (checked sc auth) h s c = some t) :
    Safe sc t ∧ (outcome h c = .send → AtScale (sc (selected h c)) (amount h c)) := by
  rw [step] at ran
  cases e : outcome h c with
  | skip =>
    rw [e] at ran
    cases ran
    exact ⟨safe,by simp⟩
  | reject => simp [e] at ran
  | send =>
    rw [e] at ran
    obtain ⟨_,fit,valid⟩ := (LedgerScale.checked_step safe).mp ran
    exact ⟨valid,fun _ => fit⟩

theorem precise (ok : Bundle files) (safe : Safe sc s) :
    CodeMoveBatch.run files (checked sc auth) h s xs = some t ↔
      CodeMoveBatch.run files auth h s xs = some t ∧ ∀ c ∈ xs, Aligned sc h c := by
  rw [CodeMoveBatch.realized ok,CodeMoveBatch.realized ok]
  induction xs generalizing s with
  | nil => simp [CodeMoveLedger.run]
  | cons c cs ih =>
    rw [CodeMoveLedger.run,CodeMoveLedger.run,Option.bind_eq_some_iff,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨u,head,tail⟩
      obtain ⟨one,fit⟩ := (step_iff safe).mp head
      obtain ⟨rest,fits⟩ := (ih (next safe head).1).mp tail
      exact ⟨⟨u,one,rest⟩,by simpa using And.intro fit fits⟩
    · rintro ⟨⟨u,head,tail⟩,all⟩
      have ran := (step_iff safe).mpr ⟨head,all c (.head _)⟩
      exact ⟨u,ran,(ih (next safe ran).1).mpr ⟨tail,fun z hit => all z (.tail _ hit)⟩⟩

theorem fits (ok : Bundle files) (safe : Safe sc s)
    (ran : CodeMoveBatch.run files (checked sc auth) h s xs = some t) :
    Safe sc t ∧ ∀ c ∈ xs, outcome h c = .send → AtScale (sc (selected h c)) (amount h c) := by
  rw [CodeMoveBatch.realized ok] at ran
  induction xs generalizing s with
  | nil =>
    cases ran
    exact ⟨safe,by simp⟩
  | cons c cs ih =>
    obtain ⟨u,head,tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨valid,fit⟩ := next safe head
    obtain ⟨done,rest⟩ := ih valid tail
    exact ⟨done,by simpa using And.intro fit rest⟩

theorem rollback (ok : Bundle files) (safe : Safe sc s) (mem : c ∈ xs) (yes : outcome h c = .send)
    (bad : ¬ tick sc (selected h c) ∣ amount h c) :
    CodeMoveBatch.commit files (checked sc auth) h s xs = s := by
  rw [CodeMoveBatch.commit]
  cases e : CodeMoveBatch.run files (checked sc auth) h s xs with
  | none => rfl
  | some t => exact (bad (((precise ok safe).mp e).2 c mem yes)).elim

end SoraSwap.CodeMoveScale
