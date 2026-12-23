/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestCustody
import SoraSwap.PublisherCleanup

/-! Project the publisher's two key reads and subsequent cleanup attempts
onto the original file. The model assumes truthful device and inode samples,
no reuse or namespace race between check and unlink, and release of helper
descriptors by close or process exit. A missing path gives no credit for
removing the original link. The projection conservatively retains that link
unless this publisher unlinked it. An open of a different object contributes
no actions on this file. -/
namespace SoraSwap.PublisherCustody

open FileCustody (Action Bytes Safe run fresh metadata observe)
open PrivateStage (finished Protected)
open PrivateCleanup (remove Removed)
open KeyContinuity (Export content written)
open ManifestCustody (Session Ready stage visit observe_append initial)
open PublisherCleanup (Target Probe Plan removed visits reclaimed result)
open StagePrivacy (view)

def owns (t : Target) : Probe → Bool
  | .observed c => c.opened.dev == t.initial.dev && c.opened.ino == t.initial.ino
  | _ => false

def actions (s : Session) (t : Target) (x : Probe) : List Action :=
  if owns t x then remove s.user s.cleaner (removed s.user t x) else []

def closeout (s : Session) (t : Target) (p : Plan) (n : Nat) :=
  visit s.user s.publisher n ++ visit s.user s.scanner n ++
    (visits s.user t p).flatMap (actions s t)

def trace (s : Session) (e : Export) (xs : List Action) (name : String) (p : Plan) :=
  xs ++ closeout s ⟨name,e.initial⟩ p (written e).length

variable {s : Session} {t : Target} {x : Probe} {p : Plan}
  {xs : List Action} {e : Export} {key : String} {name : String}

theorem owned {u : Nat} (done : removed u t x = true) : owns t x = true := by
  obtain ⟨c,rfl,_,same,dev,ino,_⟩ :=
    PublisherCleanup.authorized (PublisherCleanup.effect done).1
  simp [owns,same,dev,ino]

theorem safe (s : Session) (t : Target) (visits : List Probe) :
    Safe s.user (visits.flatMap (actions s t)) := by
  induction visits with
  | nil => simp [Safe]
  | cons a rest ih =>
    rw [List.flatMap_cons,FileCustody.Safe.append]
    refine ⟨?_,ih⟩
    unfold actions
    split
    · exact PrivateCleanup.remove_safe _ _ _
    · simp [Safe]

theorem step (s : Session) (t : Target) (x : Probe) (data : Bytes) :
    run s.user (finished 1 data) (actions s t x) =
      finished (if removed s.user t x then 0 else 1) data := by
  unfold actions
  split
  · exact PrivateCleanup.after_close ..
  · rename_i no
    simp [mt owned no,run]

theorem after (s : Session) (t : Target) (probes : List Probe) (data : Bytes) :
    run s.user (finished 1 data) (probes.flatMap (actions s t)) =
      finished (if probes.any (removed s.user t) then 0 else 1) data := by
  induction probes with
  | nil => rfl
  | cons a rest ih =>
    rw [List.flatMap_cons,FileCustody.run_append,step,List.any_cons]
    cases done : removed s.user t a with
    | false => exact ih
    | true =>
      have fixed (ys : List Probe) : run s.user (finished 0 data) (ys.flatMap (actions s t)) =
          finished 0 data := by
        induction ys with
        | nil => rfl
        | cons y ys later =>
          rw [List.flatMap_cons,FileCustody.run_append]
          have same : run s.user (finished 0 data) (actions s t y) = finished 0 data := by
            unfold actions
            split
            · cases removed s.user t y <;>
                simp [remove,run,finished,FileCustody.step,FileCustody.Control.advance,FileCustody.allowed]
            · rfl
          rw [same,later]
      exact fixed rest

theorem closeout_safe (s : Session) (t : Target) (p : Plan) (n : Nat) :
    Safe s.user (closeout s t p n) := by
  exact FileCustody.Safe.append.mpr ⟨FileCustody.Safe.append.mpr
    ⟨ManifestCustody.visit_safe _ _ _,ManifestCustody.visit_safe _ _ _⟩,safe _ _ _⟩

theorem closed (ready : Ready s key e xs) (name : String) (p : Plan) :
    let log := trace s e xs name p
    Protected s.user s.writer log ∧ stage s log =
      finished (if reclaimed s.user ⟨name,e.initial⟩ p then 0 else 1) (content key) := by
  have pre := (PrivateStage.completed ready.2.1 1 []).1
  refine ⟨PrivateCleanup.guarded (FileCustody.Safe.append.mpr ⟨pre,closeout_safe _ _ _ _⟩) _,?_⟩
  change run _ _ (_ ++ _) = _
  rw [FileCustody.run_append,← stage,initial ready,(KeyContinuity.emitted ready.1).1,closeout,
    FileCustody.run_append,FileCustody.run_append,(ManifestCustody.visited ..).2,
    (ManifestCustody.visited ..).2,after]
  rfl

theorem retired (ready : Ready s key e xs) :
    Removed s.user (stage s (trace s e xs name p)) ↔
      reclaimed s.user ⟨name,e.initial⟩ p = true := by
  rw [(closed ready name p).2]
  split
  · exact iff_of_true (PrivateCleanup.removed ..) (by assumption)
  · exact iff_of_false (fun h => Nat.one_ne_zero h.1.1) (by assumption)

theorem residual (ready : Ready s key e xs)
    (no : reclaimed s.user ⟨name,e.initial⟩ p = false) :
    let last := stage s (trace s e xs name p)
    last.control.links = 1 ∧ last.control.handles = [] ∧ last.data = written e ∧
      FileCustody.Private s.user last ∧ ¬ Removed s.user last := by
  dsimp only
  rw [(closed ready name p).2,no,(KeyContinuity.emitted ready.1).1]
  exact ⟨rfl,rfl,rfl,⟨(FileCustody.created (owner := s.user) (fd := s.writer)
    (links := 1)).1,by simp [finished]⟩,fun h => Nat.one_ne_zero h.1.1⟩

theorem retry_effect (ready : Ready s key e xs)
    (failed : PublisherCleanup.ack s.user ⟨name,e.initial⟩ p.first = false)
    (retry : removed s.user ⟨name,e.initial⟩ p.retry = true) :
    Removed s.user (stage s (trace s e xs name p)) ∧
    result s.user ⟨name,e.initial⟩ p ≠ .first := by
  exact ⟨(retired ready).mpr (PublisherCleanup.recovered failed retry).1,
    fun h => Bool.false_ne_true (failed.symm.trans (PublisherCleanup.success.mp h))⟩

/-- Outside observers see the metadata and operation outline. Hold the
cleanup probes fixed while replacing the bytes of the staged credential. -/
theorem privacy (ready : Ready s key e xs) {replacement : String}
    (size : (content key).length = (content replacement).length) :
    ∃ other ys, Ready s replacement other ys ∧ other.initial = e.initial ∧
      ∀ name p, view s.user s.writer (trace s e xs name p) =
        view s.user s.writer (trace s other ys name p) := by
  obtain ⟨cs,ys,published,inter,_,equal,_⟩ := StagePrivacy.replace ready.1 ready.2.1 size
  have m : metadata (stage s xs) = metadata (stage s ys) := congrArg Prod.snd equal
  have counter : (stage s ys).control.links = 1 :=
    (congrArg (fun z => z.1.links) m).symm.trans ready.2.2
  refine ⟨{e with chunks := cs},ys,⟨published,inter,counter⟩,rfl,?_⟩
  intro name p
  have ok := closeout_safe s ⟨name,e.initial⟩ p (content replacement).length
  have created := FileCustody.created (owner := s.user) (fd := s.writer) (links := 1)
  have left := created.history (PrivateStage.completed ready.2.1 1 []).1
  have right := created.history (PrivateStage.completed inter 1 []).1
  have same := FileCustody.independent left right ok ok m rfl
  unfold trace
  rw [(KeyContinuity.emitted ready.1).1,(KeyContinuity.emitted published).1,size]
  unfold view
  rw [observe_append,observe_append,FileCustody.run_append,FileCustody.run_append,same.1,same.2]
  have eq := congrArg Prod.fst equal
  simp only [view] at eq
  rw [eq]

end SoraSwap.PublisherCustody
