/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherReport

/-! A materialized CLI configuration is a different private file from
the staging token. The child can terminate with any exit code. On the
binding route its failure status enters the outer capture and report.
Observe only a completed materialization and zero or one complete owner
read of the same staged object, for arbitrary rendered config bytes. -/
namespace SoraSwap.PublisherConfig

open FileCustody (Action Bytes Safe run fresh metadata)
open PrivateStage (finished Protected Interleaved)
open ClientOutput (Writes Chunk)
open PublisherCleanup (Target Plan result ack visits reclaimed)
open PublisherDecision (Outcome accepted attempts)
open PublisherCapture (Capture)
open ManifestCustody (Session stage capture visit)
open StagePrivacy (view)

def code (command : Nat) (cleanup : Outcome) :=
  if accepted cleanup then command else 1

def commandResult (u : Nat) (c : Capture) (t : Target) (p : Plan) :=
  { c with exitCode := code c.exitCode (result u t p) }

def closeout (s : Session) (t : Target) (p : Plan) (n : Nat) (read : Bool) :=
  (if read then visit s.user s.publisher n else []) ++
    (visits s.user t p).flatMap (PublisherCustody.actions s t)

def Ready (s : Session) (t : Target) (data : Bytes) (chunks : List Chunk) (xs : List Action) :=
  Writes s.user t.initial 0 data chunks ∧ Interleaved s.user s.writer chunks xs ∧
    (stage s xs).control.links = 1

variable {s : Session} {xs : List Action} {c : Capture} {cfg t : Target} {p q : Plan}
  {command : Nat} {data other : Bytes} {chunks : List Chunk} {u : Nat}

theorem exit_code :
    code command (result u cfg q) = 0 ↔ command = 0 ∧ ack u cfg q.first = true := by
  simp [code,result,PublisherDecision.first_only]
  split <;> simp_all

theorem failure (failed : ack u cfg q.first = false) :
    code command (result u cfg q) = 1 ∧ attempts (result u cfg q) = 2 := by
  simp [code,result,PublisherDecision.first_only,PublisherDecision.count,failed]

theorem failed_binding (failed : ack s.user cfg q.first = false) (c : Capture)
    (xs : List Action) (t : Target) (p : Plan) (json deploy snapshot : Bool)
    (cid : PublisherReport.Status) :
    let outer := commandResult s.user c cfg q
    (PublisherBinding.run s xs outer t p).advance = false ∧
    PublisherReport.finish s xs outer t p json deploy snapshot cid = .failed ∧
    PublisherBinding.report s xs outer t p = PublisherBinding.report s xs c t p := by
  have denied : (PublisherBinding.run s xs (commandResult s.user c cfg q) t p).advance = false := by
    rw [← Bool.not_eq_true,PublisherBinding.advance_iff]
    simp [commandResult,(failure failed).1]
  exact ⟨denied,(PublisherReport.failed_binding (written := true) (cleanupOK := true) (.inl denied)).1,rfl⟩

theorem initial (ready : Ready s cfg data chunks xs) :
    stage s xs = finished 1 data ∧ capture s.user s.publisher (stage s xs) = some data := by
  obtain ⟨count,done⟩ := PrivateStage.closed ready.2.1
  have links := ready.2.2
  change stage s xs = _ at done
  rw [done] at links
  change count = 1 at links
  rw [links,(ClientOutput.exact_writes ready.1).1] at done
  rw [done]
  exact ⟨rfl,(ManifestCustody.visited ..).1⟩

theorem safe (s : Session) (t : Target) (p : Plan) (n : Nat) (read : Bool) :
    Safe s.user (closeout s t p n read) := by
  refine FileCustody.Safe.append.mpr ⟨?_,PublisherCustody.safe _ _ _⟩
  split
  · exact ManifestCustody.visit_safe _ _ _
  · simp [Safe]

theorem final_state (ready : Ready s cfg data chunks xs) (p : Plan) (read : Bool) :
    let log := xs ++ closeout s cfg p data.length read
    Protected s.user s.writer log ∧ stage s log =
      finished (if reclaimed s.user cfg p then 0 else 1) data := by
  have pre := (PrivateStage.completed ready.2.1 1 []).1
  refine ⟨PrivateCleanup.guarded (FileCustody.Safe.append.mpr ⟨pre,safe _ _ _ _ _⟩) _,?_⟩
  change run _ _ (_ ++ _) = _
  rw [FileCustody.run_append,← stage,(initial ready).1,closeout,FileCustody.run_append]
  cases read with
  | false => exact PublisherCustody.after ..
  | true =>
    simp only [↓reduceIte,(ManifestCustody.visited ..).2]
    exact PublisherCustody.after ..

theorem retired (ready : Ready s cfg data chunks xs) (p : Plan) (read : Bool) :
    PrivateCleanup.Removed s.user (stage s (xs ++ closeout s cfg p data.length read)) ↔
      reclaimed s.user cfg p = true := by
  rw [(final_state ready p read).2]
  split
  · exact iff_of_true (PrivateCleanup.removed ..) (by assumption)
  · exact iff_of_false (fun h => Nat.one_ne_zero h.1.1) (by assumption)

theorem privacy (ready : Ready s cfg data chunks xs) (size : data.length = other.length) :
    ∃ next ys, Ready s cfg other next ys ∧
      ∀ p read, view s.user s.writer (xs ++ closeout s cfg p data.length read) =
        view s.user s.writer (ys ++ closeout s cfg p other.length read) := by
  obtain ⟨next,written,shape⟩ := StagePrivacy.writes ready.1 size
  obtain ⟨ys,inter,equal,_⟩ := StagePrivacy.replay ready.2.1 shape
  have m : metadata (stage s xs) = metadata (stage s ys) := congrArg Prod.snd equal
  have counter : (stage s ys).control.links = 1 :=
    (congrArg (fun z => z.1.links) m).symm.trans ready.2.2
  refine ⟨next,ys,⟨written,inter,counter⟩,?_⟩
  intro p read
  have ok := safe s cfg p other.length read
  have created := FileCustody.created (owner := s.user) (fd := s.writer) (links := 1)
  have left := created.history (PrivateStage.completed ready.2.1 1 []).1
  have right := created.history (PrivateStage.completed inter 1 []).1
  have same := FileCustody.independent left right ok ok m rfl
  unfold view
  rw [size,ManifestCustody.observe_append,ManifestCustody.observe_append,FileCustody.run_append,
    FileCustody.run_append,same.1,same.2]
  have eq := congrArg Prod.fst equal
  simp only [view] at eq
  rw [eq]

end SoraSwap.PublisherConfig
