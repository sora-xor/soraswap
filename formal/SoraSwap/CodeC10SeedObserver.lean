/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedAdmin
import SoraSwap.CodeC10SeedDisclosure

/-! An adaptive observer can ask for any executor views between batches
of management calls. Project out permission updates entirely, including
their payloads, acceptance, recipients and even their number. The result
concerns replies and storage reads only. Neither the permission host nor
an observer of transaction timing or later authorized transfers is covered. -/
namespace SoraSwap.CodeC10SeedObserver
open CodeImage (File)
open CodeSeedAdmin (Store Call Book)
open CodeSeedViews (History Choose session display report)
open CodeC10SeedAdmin (commit pause permission)
open CodeC10SeedDisclosure (read exactRead)
open CodeC10SeedProgram (check)

variable {n : Nat} {α β : Type} {f g : File}

structure Pause (n : Nat) where
  actor : Fin n
  admin : Bool
  setting : Int
  accepted : Bool

def visible (r : Call n α) : Option (Pause n) :=
  match r.request with
  | .permission .. => none
  | .pause z => some ⟨r.host.actor,r.host.admin,z,r.accepted⟩

def update (s : Store n) (p : Pause n) : Store n :=
  if p.accepted = true ∧ p.admin = true ∧
      ((p.setting = 0 ∧ p.actor = s.config.owner) ∨
       (p.setting = 1 ∧ (p.actor = s.config.owner ∨ p.actor = s.config.guardian))) then
    {s with paused := decide (p.setting = 1)}
  else s

def schedule (batches : List (List (Call n α))) := batches.map (List.filterMap visible)

def projected (subject : Fin n) (choose : Choose n) (fuel : Nat) :
    Store n → History n → List (List (Pause n)) → Option (History n)
  | _,seen,[] => some seen
  | s,seen,changes :: tail => do
    let after := changes.foldl update s
    let next ← session (fun v => some (report v (display after subject v))) choose fuel seen
    projected subject choose fuel after next tail

variable [DecidableEq α] [DecidableEq β]

def observe (file : File) (subject : Fin n) (choose : Choose n) (fuel : Nat) :
    Book n α → History n → List (List (Call n α)) → Option (History n)
  | _,seen,[] => some seen
  | book,seen,calls :: tail => do
    let after := calls.foldl (commit file) book
    let next ← session (read file after.store subject) choose fuel seen
    observe file subject choose fuel after next tail

theorem erased (ok : check f = true) (a : Book n α) (calls : List (Call n α)) :
    (calls.foldl (commit f) a).store = (calls.filterMap visible).foldl update a.store := by
  induction calls generalizing a with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih,List.filterMap_cons]
    obtain ⟨h,q,b⟩ := r
    cases q with
    | permission p enabled =>
      rw [(permission ok a h p enabled b).1]
      rfl
    | pause z =>
      rw [pause ok]
      simp only [visible,List.foldl_cons,update,CodeSeedAdmin.CanSet]
      split <;> rename_i h <;> simp [h]

theorem exact (ok : check f = true) (subject : Fin n) (choose : Choose n)
    (fuel : Nat) (a : Book n α) (seen : History n) (calls : List (List (Call n α))) :
    observe f subject choose fuel a seen calls =
      projected subject choose fuel a.store seen (schedule calls) := by
  induction calls generalizing a seen with
  | nil => rfl
  | cons r rs ih =>
    have views (s : Store n) : read f s subject = fun v => some (report v (display s subject v)) :=
      funext (exactRead ok s subject)
    simp only [observe,schedule,List.map_cons,projected,views,erased ok,Option.bind_eq_bind]
    congr 1
    funext more
    rw [ih,erased ok]
    rfl

theorem privacy (left : check f = true) (right : check g = true)
    (a : Book n α) (b : Book n β) (xs : List (List (Call n α))) (ys : List (List (Call n β)))
    (start : a.store = b.store) (pauses : schedule xs = schedule ys)
    (subject : Fin n) (choose : Choose n) (fuel : Nat) (seen : History n) :
    observe f subject choose fuel a seen xs = observe g subject choose fuel b seen ys := by
  rw [exact left,exact right,start,pauses]

theorem publicPause (left : check f = true) (right : check g = true)
    (s t : Store n) (p q : Fin n) (changed : s.paused ≠ t.paused) :
    read f s p .config ≠ read g t q .config := by
  intro equal
  have h := (CodeC10SeedDisclosure.same left right s t p q .config).mp equal
  cases a : s.paused <;> cases b : t.paused <;> simp [display,a,b] at h changed

end SoraSwap.CodeC10SeedObserver
