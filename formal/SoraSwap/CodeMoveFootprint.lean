/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveOpening

/-!
The lookup order checked against storage is exactly the order recovered
from a successful helper execution. Changing an existing vault's payload
or any unused record cannot affect the modeled receipt or its payment.
-/
namespace SoraSwap.CodeMoveFootprint
open CodeMoveSpec
open CodeMoveStorage (Field Snapshot host present read)
open CodeMoveOpening (keys staged)
open CodeMoveImage (Bundle)
open CodeMoveReceipt (Receipt Item projected capture)
open CodeMoveSnapshot (verify)
open CodePolicy (Loaded)

variable {n : Nat} {files : List Loaded} {s t : Snapshot} {c : Call n}

def query (k : Field × String) :=
  (k.1.index,match k.1.key k.2 with | some (.name m) => some m | _ => none)

def lookups (r : Receipt n) :=
  r.values.filterMap fun item => match item with
    | .lookup field m => some (field,m)
    | _ => none

set_option maxHeartbeats 2000000 in
theorem order {h : Host} (yes : outcome h c = .send) :
    lookups (projected h c) = (keys c).map query := by
  unfold projected
  rw [yes]
  rw [send_iff] at yes
  cases k : c.kind <;> simp [k] at yes
  all_goals simp only [lookups,keys,CodeMoveReceipt.before,k]
  all_goals repeat' first | rfl | split
  all_goals simp_all

def Same (s t : Snapshot) (c : Call n) : Prop :=
  match c.kind with
  | .cover => read s .cover "" = read t .cover ""
  | .options => read s .options "" = read t .options ""
  | .margin => present s .collateral c.market = present t .collateral c.market ∧
      present s .vault c.market = present t .vault c.market ∧
      read s .collateral c.market = read t .collateral c.market
  | .perps => s.convert c.whole = t.convert c.whole
  | _ => True

theorem private_records (images : Bundle files) (eq : Same s t c) :
    capture files (host s) c = capture files (host t) c ∧
    CodeMoveBatch.dispatch files (host s) c = CodeMoveBatch.dispatch files (host t) c := by
  have reads : CodeMoveLedger.Reads (host s) (host t) c := by
    cases k : c.kind <;> simp [CodeMoveLedger.Reads,Same,k,host] at eq ⊢
    all_goals grind
  rw [CodeMoveReceipt.captured images,CodeMoveReceipt.captured images,
    CodeMoveHistory.same_receipt reads,CodeMoveBatch.dispatched images,
    CodeMoveBatch.dispatched images]
  obtain ⟨branch,sent⟩ := CodeMoveLedger.reads reads
  unfold CodeMoveDecode.proposal
  rw [← branch]
  cases e : outcome (host s) c with
  | send => rw [sent e]; exact ⟨rfl,rfl⟩
  | skip | reject => exact ⟨rfl,rfl⟩

theorem observed (images : Bundle files) (pos : 0 < c.quantity) (pay : verify files s c = true) :
    (capture files (host s) c).map lookups = some ((keys c).map query) := by
  have send := (CodeMoveJournal.matches_call images (host s) c pos).mpr
    ((CodeMoveSnapshot.accepts images pos).mp pay).2
  rw [CodeMoveBatch.dispatched images,CodeMoveDecode.proposal] at send
  rw [CodeMoveReceipt.captured images,Option.map_some]
  cases e : outcome (host s) c with
  | send => rw [order e]
  | skip | reject => simp [e] at send

theorem traced {db : StatePoint.Store} {ps : List StatePoint.Proof} {es : List StateJournal.Event}
    (images : Bundle files) (pos : 0 < c.quantity)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : CodeMoveOpening.check files s c (StatePoint.commitment db) es ps = true) :
    capture files (host (staged s db es)) c = capture files (host s) c ∧
    (capture files (host (staged s db es)) c).map lookups = some ((keys c).map query) := by
  have valid := (StateJournal.sound fits (Bool.and_eq_true_iff.mp pass).2 safe).1
  have eq := fun f m (hit : (f,m) ∈ keys c) =>
    CodeMoveOpening.same (CodeMoveOpening.agrees valid hit)
  have same : Same (staged s db es) s c := by
    cases k : c.kind <;> simp only [Same,k] <;> try trivial
    case cover => exact (eq .cover "" (by simp [keys,k])).2
    case options => exact (eq .options "" (by simp [keys,k])).2
    case margin =>
      have a := eq .collateral c.market (by simp [keys,k])
      exact ⟨a.1,(eq .vault c.market (by simp [keys,k])).1,a.2⟩
  rw [(private_records images same).1]
  exact ⟨rfl,observed images pos (Bool.and_eq_true_iff.mp pass).1⟩

end SoraSwap.CodeMoveFootprint
