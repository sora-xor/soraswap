/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestScan
import SoraSwap.ManifestSigning
import SoraSwap.PrivateCleanup
import SoraSwap.StagePrivacy

/-!
Two completed reads of the staged publisher key. The host must provide
the same one-link object through both opens and any confirmed unlink.
Each visit combines a complete sequence of successful reads. Other
processes of this uid and unrecorded handles are outside this model.
-/
namespace SoraSwap.ManifestCustody

open SigningBoundary (Seed)
open SigningFiles (Bytes)
open FileCustody (File Action fresh read step run Safe Guard metadata observe)
open PrivateStage (finished Interleaved Protected)
open PrivateCleanup (remove Removed)
open KeyContinuity (Published Export content written)
open StagePrivacy (view)

structure Session where
  user : Nat
  writer : Nat
  publisher : Nat
  scanner : Nat
  cleaner : Nat

def visit (u fd size : Nat) : List Action :=
  [.acquire ⟨u,fd⟩ false,.read ⟨u,fd⟩ 0 size,.close ⟨u,fd⟩]

def capture (u fd : Nat) (f : File) :=
  read (step u f (.acquire ⟨u,fd⟩ false)) ⟨u,fd⟩ 0 f.data.length

def second (s : Session) (f : File) :=
  run s.user f (visit s.user s.publisher f.data.length)

def captures (s : Session) (f : File) :=
  (capture s.user s.publisher f,capture s.user s.scanner (second s f))

def closeout (s : Session) (size : Nat) (unlinked : Bool) :=
  visit s.user s.publisher size ++ visit s.user s.scanner size ++ remove s.user s.cleaner unlinked

def stage (s : Session) (xs : List Action) :=
  run s.user (fresh s.user s.writer 1) xs

def Ready (s : Session) (key : String) (e : Export) (xs : List Action) :=
  Published s.user key e ∧ Interleaved s.user s.writer e.chunks xs ∧
  (stage s xs).control.links = 1

variable {s : Session} {key : String} {e : Export} {xs : List Action}

theorem visit_safe (u fd size : Nat) : Safe u (visit u fd size) := by
  simp [Safe,Guard,visit]

theorem visited (u fd : Nat) (raw : Bytes) :
    capture u fd (finished 1 raw) = some raw ∧
    run u (finished 1 raw) (visit u fd raw.length) = finished 1 raw := by
  simp [capture,run,visit,step,finished,FileCustody.Control.advance,FileCustody.allowed,
    FileCustody.rights,FileCustody.read]

theorem initial (ready : Ready s key e xs) : stage s xs = finished 1 (content key) := by
  obtain ⟨_,⟨links,h⟩,_⟩ := PrivateStage.exported ready.1 ready.2.1
  change stage s xs = _ at h
  have single := ready.2.2
  rw [h] at single
  exact h.trans (congrArg (fun n => finished n (content key)) single)

theorem same_bytes (ready : Ready s key e xs) :
    captures s (stage s xs) = (some (written e),some (written e)) := by
  rw [initial ready,(KeyContinuity.emitted ready.1).1,captures,second]
  simp only [show (finished 1 (content key)).data = content key from rfl,
    (visited _ _ _).1,(visited _ _ _).2]

theorem closeout_safe (s : Session) (n : Nat) (done : Bool) :
    Safe s.user (closeout s n done) := by
  exact FileCustody.Safe.append.mpr ⟨FileCustody.Safe.append.mpr
    ⟨visit_safe _ _ _,visit_safe _ _ _⟩,PrivateCleanup.remove_safe _ _ _⟩

theorem closed (ready : Ready s key e xs) (done : Bool) :
    let events := xs ++ closeout s (written e).length done
    Protected s.user s.writer events ∧
    stage s events = finished (if done then 0 else 1) (content key) := by
  have safe := (PrivateStage.completed ready.2.1 1 []).1
  refine ⟨PrivateCleanup.guarded (FileCustody.Safe.append.mpr ⟨safe,closeout_safe _ _ _⟩) _,?_⟩
  change run _ _ (_ ++ _) = _
  rw [FileCustody.run_append,← stage,initial ready,(KeyContinuity.emitted ready.1).1,closeout,
    FileCustody.run_append,FileCustody.run_append,(visited ..).2,(visited ..).2,
    PrivateCleanup.after_close]

theorem retired (ready : Ready s key e xs) (name : String) :
    ClientCleanup.Projection.single s.user
      ⟨name,some (e.initial.dev,e.initial.ino),e.path,e.path,e.path⟩ = true ∧
    Removed s.user (stage s (xs ++ closeout s (written e).length true)) := by
  refine ⟨(KeyContinuity.emitted ready.1).2.2.2 name,?_⟩
  rw [(closed ready true).2]
  exact PrivateCleanup.removed ..

theorem retained (ready : Ready s key e xs) :
    let f := stage s (xs ++ closeout s (written e).length false)
    f.control.links = 1 ∧ f.control.handles = [] ∧ f.data = written e ∧ ¬ Removed s.user f := by
  dsimp only
  rw [(closed ready false).2,(KeyContinuity.emitted ready.1).1]
  exact ⟨rfl,rfl,rfl,fun h => Nat.one_ne_zero h.1.1⟩

theorem observe_append (u : Nat) (start : File) (xs ys : List Action) :
    observe u start (xs ++ ys) = observe u start xs ++ observe u (run u start xs) ys := by
  induction xs generalizing start with
  | nil => rfl
  | cons e xs ih =>
    simp only [List.cons_append,observe,ih]
    rfl

/-- Extend the staging simulation through the two visits and cleanup.
The same read lengths and unlink result are observable in both histories. -/
theorem privacy (ready : Ready s key e xs) {replacement : String}
    (size : (content key).length = (content replacement).length) (done : Bool) :
    ∃ other ys, Ready s replacement other ys ∧
      view s.user s.writer (xs ++ closeout s (written e).length done) =
      view s.user s.writer (ys ++ closeout s (written other).length done) := by
  obtain ⟨cs,ys,published,inter,_,equal,_⟩ := StagePrivacy.replace ready.1 ready.2.1 size
  have m : metadata (stage s xs) = metadata (stage s ys) := congrArg Prod.snd equal
  have counter : (stage s ys).control.links = 1 :=
    (congrArg (fun p => p.1.links) m).symm.trans ready.2.2
  refine ⟨{e with chunks := cs},ys,⟨published,inter,counter⟩,?_⟩
  have safe := closeout_safe s (content replacement).length done
  have l := (FileCustody.created (fd := s.writer) (links := 1)).history (PrivateStage.completed ready.2.1 1 []).1
  have r := (FileCustody.created (fd := s.writer) (links := 1)).history (PrivateStage.completed inter 1 []).1
  have same := FileCustody.independent l r safe safe m rfl
  rw [(KeyContinuity.emitted ready.1).1,(KeyContinuity.emitted published).1,size]
  unfold view
  rw [observe_append,observe_append,FileCustody.run_append,FileCustody.run_append,
    same.1,same.2]
  have eq := congrArg Prod.fst equal
  simp only [view] at eq
  rw [eq]

end SoraSwap.ManifestCustody
