/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverABI

/-! Require a cover image and certify every matching file in the subject. -/
namespace SoraSwap.CodeCoverImage
open CodeImage (File text)
open CodeCoverBlocks
open CodeCoverABI (errorLiteral signatures dataOK)
open CodePolicy (Loaded)
open AssetAccess (Entry Role)

def root (m : Action) : CodeImage.Root := ⟨m.name,4*m.entry,m.mask⟩

def named (x : Loaded) (m : Action) :=
  x.directory.any fun r => r.method == (root m).method && r.address == (root m).address &&
    r.mask == (root m).mask

def access (bundle : List Entry) (m : Action) :=
  ((bundle.filter fun e => e.name == owner ++ "." ++ m.name).map fun e => (e.mutable,e.role)) =
    [match m with
     | .initCover => (false,Role.initializer)
     | .configureOracle | .stale | .termsSetup | .enter | .exitOnly | .sync => (true,Role.admin)
     | .heartbeat | .expire | .record => (true,Role.entry)
     | .lifecycleSetup | .tick => (true,Role.assetOps)
     | _ => if m.mask = 1 then (true,Role.assetOps) else (false,Role.anyone)]

instance (bundle : List Entry) (m : Action) : Decidable (access bundle m) := by
  unfold access; infer_instance

def errors (x : Loaded) := x.file.owner != owner || decide (errorLiteral x.file)

def scan (x : Loaded) := x.file.owner != owner ||
  (actions.all (named x) && decide (7266 ≤ (text x.file).size) &&
    signatures x.file && dataOK x.file && decide (load x.file = known))

structure Checked (x : Loaded) : Prop where
  registry : x.file.owner = owner
  declared : ∀ m, CodeImage.Complete x.file (root m)
  bound : 7266 ≤ (text x.file).size
  callable : signatures x.file = true
  data : dataOK x.file = true
  code : load x.file = known
  error : errorLiteral x.file

structure Bundle (files : List Loaded) (bundle : List Entry) : Prop where
  present : ∃ x ∈ files, Checked x
  all : ∀ x ∈ files, x.file.owner = owner → Checked x
  roles : ∀ m, access bundle m

theorem rooted {m : Action} {x : Loaded} (ok : named x m = true) :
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
    (roles : actions.all (fun m => decide (access bundle m)) = true) :
    Bundle files bundle := by
  have all (x : Loaded) (mem : x ∈ files) (name : x.file.owner = owner) : Checked x := by
    have yes := List.all_eq_true.mp ok x mem
    have table := List.all_eq_true.mp good x mem
    simp only [scan,errors,name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq] at yes table
    obtain ⟨⟨⟨⟨names,bound⟩,sig⟩,data⟩,program⟩ := yes
    exact ⟨name,fun m => rooted (names m (by cases m <;> decide)),
      bound,sig,data,program,table⟩
  obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp present
  exact ⟨⟨x,mem,all x mem (eq_of_beq hit)⟩,all,
    fun m => of_decide_eq_true (List.all_eq_true.mp roles m (by cases m <;> decide))⟩

end SoraSwap.CodeCoverImage
