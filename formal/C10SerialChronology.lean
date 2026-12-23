/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialGate

/-! A receipt matched to an earlier send within one history keeps that
witness when earlier histories are prepended. -/
namespace SerialChronology
open SoraSwap
open Ledger (State)
open MultiSigner (Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch posted)
open PostingWindow (collect)
open EarlierSend (priorSend allBefore tested check)
open WireList (Capture)
set_option Elab.async false

variable {n : Nat} {p : Population} {s : State n} {xs ys : List (Step p n)}
  {vs us : List Capture} {es : List (Event p)} {b : Batch n} {cap : Capture}
  {a d : List (List (Event p) × Batch n)}

theorem length (ok : check s xs vs = true) : (posted s xs).length = vs.length := by
  exact (PostingWindow.count s [] xs).symm.trans (tested.mp ok).1

theorem prior (earlier : List (Event p)) (ok : priorSend es b cap = true) :
    priorSend (earlier ++ es) b cap = true := by
  simp only [priorSend,Option.any_eq_true,List.any_eq_true] at ok ⊢
  obtain ⟨tag,seen,e,hit,valid⟩ := ok
  exact ⟨tag,seen,e,List.mem_append_right _ hit,valid⟩

theorem extend (earlier : List (Event p)) (ok : check s xs vs = true) :
    allBefore (collect s earlier xs) vs = true := by
  refine tested.mpr ⟨(PostingWindow.count s earlier xs).trans (length ok),?_⟩
  intro k es b cap pos slot
  obtain ⟨left,c,right,t,split,done,active,rfl,rfl,rfl⟩ := PostingWindow.occurrence pos
  exact prior earlier ((tested.mp ok).2 _ _ _ _ (PostingWindow.before split done active) slot)

theorem joined (one : allBefore a vs = true) (two : allBefore d us = true) :
    allBefore (a ++ d) (vs ++ us) = true := by
  have left := tested.mp one |>.1
  have right := tested.mp two |>.1
  rw [allBefore,List.zip_append left,List.all_append,List.length_append,List.length_append,left,right]
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,Bool.and_eq_true_iff.mpr
    ⟨(Bool.and_eq_true_iff.mp one).2,(Bool.and_eq_true_iff.mp two).2⟩⟩

theorem append (one : check s xs vs = true) (two : check (ledger s xs) ys us = true) :
    check s (xs ++ ys) (vs ++ us) = true := by
  rw [check,PostingWindow.append]
  exact joined one (extend _ two)

open Lean in
run_elab do
  for name in #[`SerialChronology.length,
      `SerialChronology.prior,
      `SerialChronology.extend,
      `SerialChronology.joined,
      `SerialChronology.append] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialChronology
