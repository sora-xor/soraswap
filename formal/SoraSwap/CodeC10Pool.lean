/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Policy
import SoraSwap.CodePoolBundle
import SoraSwap.CodePoolInverse
import SoraSwap.CodeFillAttempt

/-!
The pool's C10 certificate uses one file for the public directory, fee
helpers, fill reader, planner, and both transfer calls. The observation
below includes the ordered payload addresses up to the first failed
credit, and the final result when available. It excludes host timing.
-/
namespace SoraSwap.CodeC10Pool
open CodeC10Policy (Loaded)
open CodeC10Image (Complete subjects text)
open CodePoolBundle (root access)
open CodePoolABI (owner)
open CodePoolTable (methods Method)
open CodeFillRun (execute)
open CodeFillAttempt (observe touched)
open CodeFillResult (Funded expected)
open FillHeap (Allocated Represents Heap)
open SwapExecution (Write)
open SwapFees (Inventory)

def declared (x : Loaded) (m : Method) :=
  x.directory.any fun r => r.method == (root m).method &&
    r.address == (root m).address && r.mask == (root m).mask

def scan (check : Loaded → Bool) (x : Loaded) := x.file.owner != owner || check x

structure Checked (x : Loaded) : Prop where
  name : x.file.owner = owner
  methods : ∀ m, Complete x.file (root m)
  programs : CodePoolTable.Verified x.file
  arithmetic : CodePoolInverse.check x.file = true
  posting : CodeFillImage.Verified x.file
  planner : CodePlanImage.Verified x.file
  errors : CodePoolABI.errorLiteral x.file

structure Bundle (files : List Loaded) (roles : List AssetAccess.Entry) : Prop where
  present : ∃ x ∈ files, Checked x
  all : ∀ x ∈ files, x.file.owner = owner → Checked x
  access : ∀ m, CodePoolBundle.access roles m

theorem complete {m : Method} {x : Loaded} (hit : declared x m = true) :
    Complete x.file (root m) := by
  simp only [declared,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  obtain ⟨⟨s,pc,mask⟩,mem,⟨a,b⟩,c⟩ := hit
  have h := x.proof.all _ mem
  change s = _ at a
  change pc = _ at b
  change mask = _ at c
  subst s pc mask
  exact h

/-- Split the concrete reductions so that checking the long error
    literal does not repeat the symbolic execution of the planner. -/
theorem verified {files : List Loaded} {roles : List AssetAccess.Entry}
    (present : files.any (fun x => x.file.owner == owner) = true)
    (names : files.all (scan fun x => methods.all (declared x)) = true)
    (calls : files.all (scan fun x => CodePoolTable.check x.file) = true)
    (prices : files.all (scan fun x => CodePoolInverse.check x.file) = true)
    (posts : files.all (scan fun x => CodeFillImage.check x.file) = true)
    (plans : files.all (scan fun x => CodePlanImage.check x.file) = true)
    (errors : files.all (scan fun x => decide (CodePoolABI.errorLiteral x.file)) = true)
    (policy : methods.all (fun m => decide (access roles m)) = true) :
    Bundle files roles := by
  have all (x : Loaded) (mem : x ∈ files) (name : x.file.owner = owner) : Checked x := by
    have atPool {p : Loaded → Bool} (ok : files.all (scan p) = true) : p x = true := by
      simpa only [scan,name,bne_self_eq_false,Bool.false_or] using List.all_eq_true.mp ok x mem
    exact ⟨name,fun m => complete (List.all_eq_true.mp (atPool names) m (by cases m <;> decide)),
      CodePoolTable.verified (atPool calls),atPool prices,CodeFillImage.verified (atPool posts),
      CodePlanImage.verified (atPool plans),of_decide_eq_true (atPool errors)⟩
  obtain ⟨x,mem,hit⟩ := List.any_eq_true.mp present
  exact ⟨⟨x,mem,all x mem (eq_of_beq hit)⟩, all,
    fun m => of_decide_eq_true (List.all_eq_true.mp policy m (by cases m <;> decide))⟩

variable {x y : Loaded} {b : Nat} {m n : Heap} {r t : FillReader.Reg}
  {ws : List Write} {d : Bool} {s : Inventory}

theorem principal (ok : Checked x) (method : Method) :
    ∀ id ∈ subjects, CodeC10Flow.Possible (text x.file) method.shape.root id ↔
      method.writer = true ∧ id = 0x2c := by
  intro id hit
  have h := (ok.methods method).paths id hit
  simp only [root,Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at h
  rw [h]
  simp [subjects] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl <;> cases method <;> decide +kernel

theorem arithmetic (ok : Checked x) (c : SwapArithmetic.Config) (v : SwapArithmetic.Snapshot)
    (limit payable : Nat) :
    CodePoolInverse.runFill x.file c v limit payable =
      some (SwapArithmetic.Projection.fill c v limit payable) :=
  CodePoolInverse.fill ok.arithmetic c v limit payable

theorem posting (ok : Checked x) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (k : Int) (funds : Funded d s ws) :
    execute x.file d m r k s = some (expected d b 0 k s ws) ∧
      CodeFillBounds.Safe b ws (expected d b 0 k s ws) := by
  have ran := (CodeFillResult.accepted ok.posting region ptr rep k).mpr ⟨funds,rfl⟩
  exact ⟨ran,CodeFillBounds.bounds ok.posting region ptr rep ran⟩

/-- The handle and active rows completely determine both the read
    trace and the outcome, even if every other register and cell differs. -/
theorem independent (left : Checked x) (right : Checked y)
    (region : Allocated b) (p : r 6 = .raw b) (q : t 6 = .raw b)
    (a : Represents b m ws) (c : Represents b n ws) (dir : Bool) (k : Int) (stock : Inventory) :
    observe x.file dir m r k stock = observe y.file dir n t k stock := by
  rw [CodeFillAttempt.observed left.posting region p a,
      CodeFillAttempt.observed right.posting region q c,
      CodeFillBounds.independent left.posting right.posting region p q a c]

theorem firstFault (pre : List Write) (w : Write) (tail : List Write)
    (funds : Funded d s pre) (fee : w.fee ≠ 0) (empty : (s w.key d).total = 0) :
    touched d s (pre ++ w :: tail) = pre.length + 1 := by
  induction pre with
  | nil => simp [touched,CodeFillCredit.Ready,fee,empty]
  | cons a rest ih =>
    have ready := funds a (by simp)
    have prior : Funded d s rest := fun v h => funds v (by simp [h])
    simp only [List.cons_append,touched,ite_eq_left ready,ih prior,List.length_cons]
    omega

/-- No payload after the first failed credit is observed. The suffix,
    its length and the initial cursor are unconstrained. -/
theorem rejected (ok : Checked x) (region : Allocated b) (ptr : r 6 = .raw b)
    {pre tail : List Write} {w : Write} (rep : Represents b m (pre ++ w :: tail))
    (funds : Funded d s pre) (fee : w.fee ≠ 0) (empty : (s w.key d).total = 0) (k : Int) :
    observe x.file d m r k s = some (List.range' (b+16) (4*(pre.length+1)) 8,none) := by
  have stopped : execute x.file d m r k s = none :=
    (CodeFillResult.denied ok.posting region ptr rep k).mpr ⟨w,by simp,fee,empty⟩
  rw [CodeFillAttempt.observed ok.posting region ptr rep,
      firstFault pre w tail funds fee empty,stopped]

end SoraSwap.CodeC10Pool
