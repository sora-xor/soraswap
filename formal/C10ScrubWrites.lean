/- SPDX-License-Identifier: Apache-2.0 -/
import C10ScrubReplayed
import C10ScrubTransfer

/-! Restore the reserve-writer fixture from initially untagged memory.
A private heap write supersedes an earlier public one. Two private
ranges must fit before the diagnostic recorder can accept three rows. -/
namespace ScrubWrites
open SoraSwap
open CodeC10ScrubHistory (Edit)
open CodeC10ScrubReplay (Source rebuild)
open CodeC10ScrubReplayTree (Batch capture Explained)
open CodeC10ScrubState (Image)
open CodeC10Bitmap (Byte)
open CodeC10Region (Memory memory inside)
open ScrubCover (old plan loaded actual event)
open GuestCover (seed ctx payment)
open OwnerCover (policy)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def edits (b earlier : Byte) (slots : Nat) : List Edit :=
  [⟨⟨⟨0x300000,0x300001⟩,fun _ => b⟩,true,slots⟩,
   ⟨⟨⟨0x110000,0x110002⟩,fun _ => b⟩,true,1⟩,
   ⟨⟨⟨0x110001,0x110002⟩,fun _ => earlier⟩,false,1⟩]

def origin (b : Byte) (rows : Nat) : Image :=
  {old b rows with mem := seed.mem, labels := []}

def batch (b earlier : Byte) (slots rows : Nat) : Batch :=
  ⟨⟨⟨origin b rows,edits b earlier slots⟩,seed,true⟩,[]⟩

theorem overwritten (m : Memory) (b earlier : Byte) (slots : Nat) :
    memory m ((edits b earlier slots).map Edit.write) =
      fun i => if i = 0x110000 ∨ i = 0x110001 ∨ i = 0x300000 then b else m i := by
  funext i
  simp only [edits,List.map_cons,List.map_nil,memory,inside,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hit : i = 0x110000 ∨ i = 0x110001 ∨ i = 0x300000
  · rcases hit with rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right hit]

theorem reconstructed (b earlier : Byte) (rows : Nat) :
    rebuild ⟨origin b rows,edits b earlier 2⟩ = some (old b rows) := by
  have ok : CodeC10ScrubReplay.withinBounds (origin b rows) (edits b earlier 2) = true := by rfl
  have run : CodeC10ScrubHistory.replay (origin b rows).labels (edits b earlier 2) =
      some (old b rows).labels := by
    change CodeC10ScrubHistory.replay [] (edits 0 0 2) = some [⟨0x110000,0x110002⟩,⟨0x300000,0x300001⟩]
    decide +kernel
  rw [rebuild,ite_eq_left ok,CodeC10ScrubHistory.apply,run,overwritten]
  rfl

theorem restored (b earlier : Byte) (rows : Nat) :
    capture (batch b earlier 2 rows) = some (plan b rows) := by
  simp only [capture,batch,CodeC10ScrubReplayTree.request,reconstructed,bind,pure,
    CodeC10ScrubReplayTree.branches,Option.bind_some]
  rfl

theorem tooFewSlots (b earlier : Byte) (rows : Nat) :
    capture (batch b earlier 1 rows) = none := by rfl

theorem tooFewRows (b earlier : Byte) :
    (capture (batch b earlier 2 2)).bind (CodeC10ScrubTree.prepare policy) = none := by
  rw [restored,Option.bind_some,ScrubCover.denied]

theorem launched (b earlier : Byte) :
    (capture (batch b earlier 2 3)).bind (CodeC10ScrubTree.prepare policy) = some (loaded,[]) ∧
    Explained (batch b earlier 2 3) loaded [] := by
  have go := ScrubCover.prepared b
  rw [restored,Option.bind_some]
  exact ⟨go,CodeC10ScrubReplayTree.explained
    (CodeC10ScrubReplayTree.captured.mp (restored b earlier 3)) (CodeC10ScrubTree.prepared.mp go)⟩

open CoverPayment (directory chain steps)
open ScrubCover (guest visit)
open IdentifierSamples (profile)
open CodeC10ArgumentSelection (start)

def select (a : Batch) (s : Ledger.State 2) (allow : Ledger.Admit 2) := do
  let p ← capture a
  let (e,_) ← CodeC10ScrubTree.prepare policy p
  start profile chain directory (CodeC10OwnerTree.seed policy e) s (steps allow)

theorem paymentSelected (b earlier : Byte) {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    (ok : Ledger.run allow s [payment.op] = some t) :
    select (batch b earlier 2 3) s allow = some guest ∧
    CodeC10OwnerJournal.At OwnerCover.cfg guest visit ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment := by
  refine ⟨?_,(ScrubTransfer.paymentStep ok).1,ScrubTransfer.paid⟩
  simp only [select,restored,bind,Option.bind_some,ScrubCover.prepared]
  exact ScrubTransfer.submitted ok

def invalid (b earlier : Byte) : Batch :=
  let good := (batch b earlier 2 3).root
  let bad := {good with source :=
    ⟨origin b 3,[⟨⟨⟨0x200000,0x200001⟩,fun _ => b⟩,false,1⟩]⟩}
  ⟨good,[.child "parent" good [.child "child" bad []]]⟩

theorem badChild (b earlier : Byte) : capture (invalid b earlier) = none := by
  have ok : CodeC10ScrubReplayTree.request (batch b earlier 2 3).root =
      some (plan b 3).root := by
    simp only [CodeC10ScrubReplayTree.request,batch,reconstructed,bind,pure,Option.bind_some]
    rfl
  simp only [invalid,capture,CodeC10ScrubReplayTree.branches,ok,bind,Option.bind_some]
  rfl

open Lean in
run_elab do
  for name in #[`ScrubWrites.overwritten,
      `ScrubWrites.reconstructed,
      `ScrubWrites.restored,
      `ScrubWrites.tooFewSlots,
      `ScrubWrites.tooFewRows,
      `ScrubWrites.launched,
      `ScrubWrites.paymentSelected,
      `ScrubWrites.badChild] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ScrubWrites
