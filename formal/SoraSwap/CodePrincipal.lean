/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePhysical
import SoraSwap.CodePublish

/-!
Join physical sites, control flow and the exact principal ABI preparation.
Every modeled invocation, including an imported one, has a terminal
entrypoint whose history contains the entire publication sequence.
-/
namespace SoraSwap.CodePrincipal
open AssetAccess (Entry Op)
open CodePolicy (Loaded number)
open CodeImage (text header Root)
open CodePassage (Marks distance History Sequential)
open CodePhysical (Index Site Has Rows)
open CodeTargets (Hash Directory)
open CodePublish (width Verified)

def check (x : Loaded) (m : Marks) (row : String × List Site) :=
  (x.directory.all fun r => distance m (r.address / 4) == 0) &&
    row.2.all fun p => p.2 == 0xa9 ||
      (distance m p.1 == width p.2 && CodePublish.check x.file p.1 p.2)

inductive Frames : List Loaded → Index → Prop
  | nil : Frames [] []
  | cons {x : Loaded} {xs row rs} (m : Marks) (depth : Nat) :
      CodePassage.check (text x.file) m depth = true →
      check x m row = true → Frames xs rs → Frames (x :: xs) (row :: rs)

variable {files : List Loaded} {rs : Index} {x : Loaded} {pc : Nat} {op : Op}
  {s : CodeFlow.State} {prior : List Nat} {r : Root} {e : Entry}
  {bundle : List Entry} {hash : Hash} {dir : Directory}

structure Covered (x : Loaded) (pc : Nat) (op : Op) : Prop where
  frame : Verified x.file pc (number op)
  history : ∀ r ∈ x.directory, ∀ (s : CodeFlow.State) prior, s.pc = pc →
    History (text x.file) (r.address / 4) s prior →
    Sequential (text x.file) (r.address / 4) pc (width (number op)) prior

theorem covered (listed : Rows files rs) (frames : Frames files rs) (mem : x ∈ files)
    (hit : Has x pc (number op)) : Covered x pc op := by
  induction listed with
  | nil => contradiction
  | cons d row _ ih =>
    cases frames with
    | cons m depth passage checked rest =>
      rcases List.mem_cons.mp mem with rfl | later
      · have inside := (CodePhysical.row_iff row).mpr hit
        simp only [check,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at checked
        have notCall : number op ≠ 0xa9 := by cases op <;> decide
        obtain ⟨count,valid⟩ := (checked.2 _ inside).resolve_left notCall
        refine ⟨CodePublish.verified valid,?_⟩
        intro root entry state xs atPC path
        have control := CodePassage.checked passage
        have safe := CodePassage.bounded control (x.proof.all root entry).2.2.1
        have straight := (CodePassage.straight control safe (checked.1 root entry) path).1
        change distance m pc = width (number op) at count
        rwa [atPC,count] at straight
      · exact ih rest later

def Terminal (files : List Loaded) (op : Op) :=
  ∃ x ∈ files, ∃ r ∈ x.directory, ∃ s prior,
    History (text x.file) (r.address / 4) s prior ∧
    CodeFlow.instruction (text x.file) s.pc = .host (number op) ∧
    Sequential (text x.file) (r.address / 4) s.pc (width (number op)) prior ∧
    Verified x.file s.pc (number op)

theorem terminal (listed : Rows files rs) (frames : Frames files rs)
    (call : CodeExecution.Invocation files bundle hash dir (number op) e) :
    Terminal files op := by
  induction call with
  | nested _ _ _ _ ih => exact ih
  | localCall seen =>
    obtain ⟨z,mem,method,address,entry,_,state,run,word⟩ := seen.seen
    have directory := (CodeHeader.checked (h := header z.file) (by
      have good := z.proof.valid
      simp only [CodeImage.layout,Bool.and_eq_true] at good
      exact good.2)).1
    rw [Option.some.inj (directory.symm.trans z.proof.directory)] at entry
    obtain ⟨root,inside,h⟩ := List.mem_map.mp entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rw [← CodeImage.fetch_eq] at word
    have control := z.proof.all root inside
    have site : Has z state.pc (number op) :=
      ⟨(control.2.2.2.2 _ run).1,word,by cases op <;> decide⟩
    have verified := covered listed frames mem site
    obtain ⟨xs,path⟩ := CodePassage.history run
    exact ⟨z,mem,root,inside,state,xs,path,word,verified.history root inside _ xs rfl path,verified.frame⟩

structure Result (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) : Prop where
  execution : CodeExecution.Result files bundle hash dir
  direct : ∀ x ∈ files, ∀ pc op, Has x pc (number op) → Covered x pc op
  invoked : ∀ e ∈ bundle, ∀ op, CodeExecution.Invocation files bundle hash dir (number op) e →
    CodeTrace.Permission bundle e op ∧ Terminal files op

theorem verified {counts : List Nat} (ok : CodePhysical.Result files bundle hash dir rs counts)
    (listed : Rows files rs) (frames : Frames files rs) : Result files bundle hash dir :=
  ⟨ok.execution,fun _ mem _ _ hit => covered listed frames mem hit,
    fun _ mem _ call => ⟨ok.execution.permitted _ mem _ call,terminal listed frames call⟩⟩

end SoraSwap.CodePrincipal
