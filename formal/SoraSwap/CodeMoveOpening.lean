/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveSnapshot

/-!
For a proposed payment, bind the relevant bytes of the helper snapshot
to a checked state journal. Earlier updates, including deletes, shadow
the opening store. A repeated collateral observation requires no second
opening. The prefix is an explicit input to the checker.
-/
namespace SoraSwap.CodeMoveOpening
open CodeMoveSpec (Call)
open CodeMoveStorage (Snapshot Field location present read host)
open CodeMoveSnapshot (verify Supports)
open CodePolicy (Loaded)
open StateJournal (Image Event Valid)
open StatePoint (Proof Store commitment)

variable {n : Nat} {files : List Loaded} {s : Snapshot} {c : Call n} {db : Store}
  {es : List Event} {ps : List Proof} {f : Field} {m : String} {t : Image}

def keys (c : Call n) : List (Field × String) :=
  match c.kind with
  | .cover => [(.cover,"")]
  | .options => [(.options,"")]
  | .margin => [(.collateral,c.market),(.vault,c.market),(.collateral,c.market)]
  | _ => []

def observations (s : Snapshot) (ks : List (Field × String)) :=
  ks.flatMap fun k =>
    (location s k.1 k.2).toList.map fun p => Event.get p (s.db p)

def journal (s : Snapshot) (es : List Event) (c : Call n) :=
  es ++ observations s (keys c) ++ [.payment]

def check (files : List Loaded) (s : Snapshot) (c : Call n) (root : StateRoot.Word)
    (es : List Event) (ps : List Proof) :=
  verify files s c && StateJournal.accepts root ps (journal s es c)

def EqualAt (s : Snapshot) (t : Image) (f : Field) (m : String) :=
  ∀ p, location s f m = some p → t p = s.db p

theorem unchanged (s : Snapshot) (ks : List (Field × String)) (t : Image) :
    (observations s ks).foldl StateJournal.apply t = t := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [observations,List.flatMap_cons,List.foldl_append]
    cases location s k.1 k.2 <;> exact ih

theorem agrees (ok : Valid t (journal s es c)) (mem : (f,m) ∈ keys c) :
    EqualAt s (es.foldl StateJournal.apply t) f m := by
  obtain ⟨l,r,split⟩ := List.append_of_mem mem
  intro p pos
  have eq : journal s es c =
      (es ++ observations s l) ++ .get p (s.db p) :: (observations s r ++ [.payment]) := by
    simp [journal,split,observations,pos,List.append_assoc]
  have hit := ok _ _ _ eq
  rw [List.foldl_append,unchanged] at hit
  exact hit

theorem same (agree : EqualAt s t f m) :
    present {s with db := t} f m = present s f m ∧ read {s with db := t} f m = read s f m := by
  have loc : location {s with db := t} f m = location s f m := rfl
  unfold present CodeMoveStorage.read
  rw [loc]
  cases eq : location s f m with
  | none => exact ⟨rfl,rfl⟩
  | some p => simp only [Option.bind_eq_bind,Option.bind_some,agree p eq,and_self]

theorem supported (ok : Valid t (journal s es c)) :
    Supports {s with db := es.foldl StateJournal.apply t} c ↔ Supports s c := by
  have equal := fun f m (mem : (f,m) ∈ keys c) => same (agrees ok mem)
  cases k : c.kind <;> simp only [Supports,k] <;> try rfl
  case cover => rw [(equal .cover "" (by simp [keys,k])).2]
  case options => rw [(equal .options "" (by simp [keys,k])).2]
  case margin =>
    rw [(equal .vault c.market (by simp [keys,k])).1,
      (equal .collateral c.market (by simp [keys,k])).2]

def staged (s : Snapshot) (db : Store) (es : List Event) : Snapshot :=
  {s with db := es.foldl StateJournal.apply (StatePoint.read db)}

theorem bound (images : CodeMoveImage.Bundle files) (pos : 0 < c.quantity)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : check files s c (commitment db) es ps = true) :
    verify files (staged s db es) c = true ∧
    (ps.map Proof.path).Nodup ∧
    ∀ p, p ∈ ps.map Proof.path ↔ p ∈ StateJournal.needed (journal s es c) := by
  obtain ⟨pay,reads⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨valid,distinct,required⟩ := StateJournal.sound fits reads safe
  have support := (supported valid).mpr ((CodeMoveSnapshot.exact_check images pos).mp pay)
  exact ⟨(CodeMoveSnapshot.exact_check images pos).mpr support,distinct,required⟩

theorem paid (images : CodeMoveImage.Bundle files) (positive : 0 < c.quantity)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : check files s c (commitment db) es ps = true)
    {auth : Ledger.Admit n} {u v : Ledger.State n}
    (step : Ledger.step auth u (CodeMoveJournal.recorded c) = some v) :
    CodeMoveBatch.run files auth (host (staged s db es)) u [c] = some v :=
  CodeMoveSnapshot.posted images positive (bound images positive fits safe pass).1 step

end SoraSwap.CodeMoveOpening
