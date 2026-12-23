/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveDecode
import SoraSwap.CodeMoveLedger
import SoraSwap.CodeMoveCatalog

/-!
Choose a helper image by owner and run it on the call's actual branch
inputs. Sequence the decoded effects, then use the ordinary ledger with
its check at each intermediate balance. No image, trap, decode failure
or refused operation can commit a prefix.
-/
namespace SoraSwap.CodeMoveBatch
open CodeMoveSpec
open CodeMoveImage (Bundle Verified)
open CodeMoveMachine (Result interpret)
open CodeMoveDecode (effects proposal)
open CodePolicy (Loaded)
open Ledger (Op State Admit)

variable {n : Nat} {files : List Loaded} {k : Kind} {h : Host} {c : Call n}
  {xs : List (Call n)} {auth : Admit n} {s t : State n}

def select (files : List Loaded) (k : Kind) :=
  files.find? fun x => x.file.owner == (CodeMoveBlocks.site k).owner

def observe (files : List Loaded) (h : Host) (c : Call n) : Option Result := do
  let x ← select files c.kind
  interpret x.file c.kind (flags h c)

def dispatch (files : List Loaded) (h : Host) (c : Call n) :=
  (observe files h c).bind (effects h c)

def collect (files : List Loaded) (h : Host) : List (Call n) → Option (List (Op n))
  | [] => some []
  | c :: cs => do
    let head ← dispatch files h c
    let tail ← collect files h cs
    return head ++ tail

def run (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :=
  (collect files h xs).bind (Ledger.run auth s)

def commit (files : List Loaded) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :=
  (run files auth h s xs).getD s

theorem chosen (ok : Bundle files) (k : Kind) :
    ∃ x ∈ files, select files k = some x ∧ Verified x.file k := by
  obtain ⟨y,mem,image⟩ := ok.present k
  cases e : select files k with
  | none => exact False.elim (List.find?_eq_none.mp e y mem (beq_iff_eq.mpr image.owner))
  | some x =>
    have hit := List.mem_of_find?_eq_some e
    have name := List.find?_some e
    exact ⟨x,hit,rfl,ok.all k x hit (beq_iff_eq.mp name)⟩

theorem observed (ok : Bundle files) (h : Host) (c : Call n) :
    observe files h c = some (CodeMoveTrace.trace c.kind (flags h c)) := by
  obtain ⟨x,_,found,image⟩ := chosen ok c.kind
  rw [observe,found]
  exact CodeMoveTrace.executed image _

theorem dispatched (ok : Bundle files) (h : Host) (c : Call n) :
    dispatch files h c = proposal h c := by
  rw [dispatch,observed ok]
  exact CodeMoveDecode.decoded h c

theorem collected (ok : Bundle files) (ops : List (Op n)) :
    collect files h xs = some ops ↔
      CodeMoveLedger.Passed h xs ∧ ops = CodeMoveLedger.transfers h xs := by
  induction xs generalizing ops with
  | nil => simp [collect,CodeMoveLedger.Passed,CodeMoveLedger.transfers,eq_comm]
  | cons c cs ih =>
    have guards : CodeMoveLedger.Passed h (c :: cs) ↔
        (∀ id, outcome h c ≠ .reject id) ∧ CodeMoveLedger.Passed h cs := by
      simp [CodeMoveLedger.Passed]
    rw [collect,dispatched ok,guards]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,ih]
    cases e : outcome h c <;>
      simp [proposal,e,CodeMoveLedger.transfers,eq_comm,and_assoc]

theorem realized (ok : Bundle files) :
    run files auth h s xs = CodeMoveLedger.run auth h s xs := by
  apply Option.ext
  intro u
  change run files auth h s xs = some u ↔ CodeMoveLedger.run auth h s xs = some u
  simp [run,Option.bind_eq_some_iff,collected ok,CodeMoveLedger.run_iff,and_assoc]

theorem exact_commit (ok : Bundle files) :
    commit files auth h s xs = CodeMoveLedger.commit auth h s xs := by
  rw [commit,realized ok,CodeMoveLedger.commit]

theorem admitted (ok : Bundle files) :
    run files auth h s xs = some t ↔
    CodeMoveLedger.Passed h xs ∧ FundingLedger.Funded s (CodeMoveLedger.transfers h xs) ∧
    FundingAdmission.permits auth s (CodeMoveLedger.transfers h xs) = true ∧
    t = FundingLedger.book s (CodeMoveLedger.transfers h xs) := by
  rw [realized ok,CodeMoveLedger.admitted]

theorem conserved (ok : Bundle files) (auth : Admit n) (h : Host) (s : State n) (xs : List (Call n)) :
    (commit files auth h s xs).policy = s.policy ∧ (commit files auth h s xs).supply = s.supply ∧
    (Ledger.Backed s → Ledger.Backed (commit files auth h s xs)) := by
  rw [exact_commit ok]
  exact CodeMoveLedger.conserved auth h s xs

end SoraSwap.CodeMoveBatch
