/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralReceipt
import SoraSwap.Privacy

/-!
Determine the ordered publications, symbolic outcome and payment proposal
using a redacted row. The public view's concrete return values are handled
separately by CodeReferralRead.
-/
namespace SoraSwap.CodeReferralPrivacy
open CodeReferralSelect (Frame select)
open CodeReferralBlocks (Action)
open CodeReferralMachine (Cell Event)
open CodeReferralReceipt (report resolve values effects Receipt)
open CodeReferralPlan (plan)
open CodePolicy (Loaded)
open ReferralExecution (Member Registry Config blank)
open CodeReferralSelect.Frame (row portion left)
open CodeReferralSpec (key value fixed)

variable {n m : Nat}

def keep (f : Frame n m) (i : Fin m) : Member n m :=
  let r := f.book i
  let present := r.owner.map fun _ => f.actor
  let linked := r.parent.map fun _ => f.member
  match f.method with
  | .claim =>
    if i = f.member then ⟨r.owner,none,r.pending,0,0,0⟩ else blank
  | .accrue | .mirror =>
    if i = f.member then ⟨present,linked,0,0,0,0⟩ else blank
  | .parent =>
    if i = f.member ∨ i = f.parent then ⟨present,none,0,0,0,0⟩ else blank
  | .bind =>
    if i = f.member then ⟨present,none,0,0,0,0⟩ else blank
  | _ => blank

def mask (f : Frame n m) : Frame n m := {f with book := keep f}

variable {x : Loaded} {f : Frame n m}

theorem selected (f : Frame n m) : select (mask f) = select f := by
  cases act : f.method <;>
    simp [mask,keep,select,act,CodeReferralSelect.setup,CodeReferralSelect.link,
      CodeReferralSelect.claim,CodeReferralSelect.accrual,CodeReferralSelect.shares,row,portion,left] <;> rfl

theorem planned (f : Frame n m) : effects (plan (mask f)) = effects (plan f) := by
  cases act : f.method <;>
    simp [mask,keep,plan,CodeReferralPlan.bind,CodeReferralPlan.link,CodeReferralPlan.accrue,
      CodeReferralPlan.claim,act,row,effects,CodeReferralPlan.enroll,apply_ite (Option.map (fun q : CodeReferralExecution.Proposal n m => q.op.toList))]
  all_goals split <;> rename_i pass <;> simp [pass]

theorem same_item {v : Cell} (pub : Event.publish v ∈ (CodeReferralSpec.spec (select f)).log) :
    resolve (mask f) v = resolve f v := by
  have bounded := Bool.and_eq_true_iff.mp (List.all_eq_true.mp CodeReferralFootprint.inspected
    _ (CodeReferralSpec.exhaustive (select f)))
  have mem := List.all_eq_true.mp (Bool.and_eq_true_iff.mp bounded.1).1 _ pub
  simp only [CodeReferralFootprint.allowed,CodeReferralSelect.entry,List.contains_iff_mem] at mem
  cases h : f.method <;> simp [h,CodeReferralFootprint.published] at mem <;>
    repeat' first | (obtain rfl|mem := mem) | (subst v) | rfl |
      (solve | simp [resolve,mask,keep,h,row,value,key])

def projected (f : Frame n m) : Option (Receipt n m) := do
  let r := CodeReferralSpec.spec (select f)
  let items ← (values r).mapM (resolve f)
  return ⟨r,items,effects (plan f)⟩

private theorem agree {α β : Type} {g h : α → Option β} {l : List α}
    (eq : ∀ x ∈ l, g x = h x) : l.mapM g = l.mapM h := by
  induction l with
  | nil => rfl
  | cons a b ih =>
    simp only [List.mapM_cons,eq a (by simp),ih (fun x m => eq x (by simp [m]))]

theorem disclosure (ok : CodeReferralImage.Checked x) :
    report x.file f = projected (mask f) := by
  have items : (values (CodeReferralSpec.spec (select f))).mapM (resolve (mask f)) =
      (values (CodeReferralSpec.spec (select f))).mapM (resolve f) := by
    apply agree
    intro v mem
    obtain ⟨e,hit,eq⟩ := List.mem_filterMap.mp mem
    cases e <;> simp at eq
    subst v
    exact same_item hit
  simp [report,projected,CodeReferralDecode.actual ok,
    CodeReferralPlan.proposed ok,selected,planned,items]

theorem independent (ok : CodeReferralImage.Checked x)
    (frames : Privacy.Secrets → Frame n m)
    (same : ∀ i j, mask (frames i) = mask (frames j)) :
    ∀ i j, report x.file (frames i) = report x.file (frames j) := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

open CodeReferralHistory (Attempt permitted)
open CodeReferralSelect (input)

def observe (file : CodeImage.File) (d : Option Nat) (c : Config n) (s : Registry n m)
    (a : Attempt n m) :=
  (if permitted a then report file (input d c s.book a) else none,
   (CodeReferralCommit.execute file d c s a).isSome)

theorem admission {c e : Config n} {s t : Registry n m} {a b : Attempt n m} {d g : Option Nat}
    (ok : CodeReferralImage.Checked x) (role : permitted a = permitted b)
    (same : mask (input d c s.book a) = mask (input g e t.book b)) :
    observe x.file d c s a = observe x.file g e t b ↔
      (CodeReferralCommit.execute x.file d c s a).isSome =
      (CodeReferralCommit.execute x.file g e t b).isSome := by
  simp only [observe,role,disclosure ok,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeReferralPrivacy
