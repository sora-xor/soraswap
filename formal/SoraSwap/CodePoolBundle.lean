/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolTable
import SoraSwap.CodeFillImage
import SoraSwap.CodePlanImage

/-!
Every retained pool must implement the public quote, execution account
and three swap entrypoints with the expected source roles. Link these
programs to the arithmetic and terminal checks on the very same file.
-/
namespace SoraSwap.CodePoolBundle
open CodeImage (File text Root subjects)
open CodePoolTable (methods Method Verified)
open CodePoolABI (owner errorLiteral)
open CodePolicy (Loaded)
open AssetAccess (Entry Role)

def root (m : Method) : Root := ⟨m.name,4*m.shape.root,if m.writer then 1 else 0⟩

def named (x : Loaded) (m : Method) :=
  x.directory.any fun r => r.method == (root m).method && r.address == (root m).address &&
    r.mask == (root m).mask

def access (bundle : List Entry) (m : Method) :=
  ((bundle.filter fun e => e.name == owner ++ "." ++ m.name).map fun e => (e.mutable,e.role)) =
    [(m.writer,if m.writer then Role.assetOps else Role.anyone)]

instance (bundle : List Entry) (m : Method) : Decidable (access bundle m) := by
  unfold access; infer_instance

def errors (x : Loaded) := x.file.owner != owner || decide (errorLiteral x.file)

def scan (x : Loaded) := x.file.owner != owner ||
  (methods.all (named x) && CodePoolTable.check x.file && CodePoolInverse.check x.file &&
    CodeFillImage.check x.file && CodePlanImage.check x.file)

structure Checked (x : Loaded) : Prop where
  pool : x.file.owner = owner
  declared : ∀ m, CodeImage.Complete x.file (root m)
  programs : Verified x.file
  arithmetic : CodePoolInverse.check x.file = true
  posting : CodeFillImage.Verified x.file
  planner : CodePlanImage.Verified x.file
  error : errorLiteral x.file

structure Bundle (files : List Loaded) (bundle : List Entry) : Prop where
  present : ∃ x ∈ files, Checked x
  all : ∀ x ∈ files, x.file.owner = owner → Checked x
  roles : ∀ m, access bundle m

theorem rooted {m : Method} {x : Loaded} (ok : named x m = true) :
    CodeImage.Complete x.file (root m) := by
  simp only [named,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,pc,mask⟩,mem,⟨a,b⟩,c⟩ := ok
  have h := x.proof.all _ mem
  change s = _ at a
  change pc = _ at b
  change mask = _ at c
  subst s pc mask
  exact h

theorem verified {files : List Loaded} {bundle : List Entry}
    (present : files.any (fun x => x.file.owner == owner) = true)
    (good : files.all errors = true) (ok : files.all scan = true)
    (roles : methods.all (fun m => decide (access bundle m)) = true) :
    Bundle files bundle := by
  have all (x : Loaded) (mem : x ∈ files) (name : x.file.owner = owner) : Checked x := by
    have yes := List.all_eq_true.mp ok x mem
    have table := List.all_eq_true.mp good x mem
    simp only [scan,errors,name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq] at yes table
    obtain ⟨⟨⟨⟨names,programs⟩,arithmetic⟩,posting⟩,planner⟩ := yes
    exact ⟨name,fun m => rooted (names m (by cases m <;> decide)),
      CodePoolTable.verified programs,arithmetic,CodeFillImage.verified posting,
      CodePlanImage.verified planner,table⟩
  obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp present
  exact ⟨⟨x,mem,all x mem (eq_of_beq hit)⟩,all,
    fun m => of_decide_eq_true (List.all_eq_true.mp roles m (by cases m <;> decide))⟩

theorem principal {x : Loaded} (ok : Checked x) (m : Method) :
    ∀ id ∈ subjects, CodeFlow.Possible (text x.file) m.shape.root id ↔
      m.writer = true ∧ id = 0x2c := by
  intro id hit
  have h := (ok.declared m).2.2.2.1 id hit
  simp only [root,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  rw [h]
  simp [subjects] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> cases m <;> decide +kernel

end SoraSwap.CodePoolBundle
