/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyCustody

/-!
A local replay checker for successful CLI exports. It takes a private
in-memory witness, never a public log. Start after allocation and the
owner's successful fchmod. Publication is link then unlink. At each
write and the final sync, replay intervening actions up to fstat and
lstat separately. The host still supplies the actual observations,
object identity, timestamps and system call outcomes.
-/
namespace SoraSwap.PrivateSamples
open FileCustody (Action Bytes File fresh run)
open PrivateStage (localAction active finished Interleaved Protected)
open FileIdentity (Stamp)
open ClientOutput (Chunk Writes outputCheck)
open KeyContinuity (Export Published content written)

structure Gap where
  prior : List Action
  between : List Action
  later : List Action

structure Round where
  gap : Gap
  chunk : Chunk

structure Log where
  initial : Stamp
  rounds : List Round
  sync : Gap
  fd : Stamp
  path : Stamp

def Gap.actions (g : Gap) := g.prior ++ g.between ++ g.later

def Round.actions (user writer : Nat) (x : Round) :=
  x.gap.actions ++ [.append ⟨user,writer⟩ x.chunk.bytes]

def Log.file (log : Log) : Export :=
  ⟨log.initial,log.rounds.map Round.chunk,log.fd,log.path⟩

def Log.events (log : Log) (user writer : Nat) :=
  [.link,.unlink] ++ log.rounds.flatMap (Round.actions user writer) ++
    log.sync.actions ++ [.close ⟨user,writer⟩]

variable {user writer : Nat} {opened fd path : Stamp} {s : File}
  {writtenSoFar remaining : Bytes} {g : Gap} {x : Round} {xs : List Round}
  {log : Log} {key : String}

/-- Both samples must be of the active writer's object with exactly
    one link and the exact bytes consumed by prior writes. -/
def Aligned (user writer : Nat) (opened : Stamp) (s : File) (prior : Bytes)
    (g : Gap) (fd path : Stamp) :=
  outputCheck user prior.length opened fd path ∧
  g.actions.filter (localAction user) = [] ∧
  run user s g.prior = active user writer 1 prior ∧
  run user s (g.prior ++ g.between) = active user writer 1 prior

def sample (user writer : Nat) (opened : Stamp) (s : File) (prior : Bytes)
    (g : Gap) (fd path : Stamp) : Bool :=
  decide (Aligned user writer opened s prior g fd path)
    (self := by unfold Aligned outputCheck; infer_instance)

theorem sample_iff :
    sample user writer opened s writtenSoFar g fd path = true ↔
      Aligned user writer opened s writtenSoFar g fd path := by
  unfold sample
  simp

def loop (user writer : Nat) (opened : Stamp) (sync : Gap) (fd path : Stamp) :
    File → Bytes → Bytes → List Round → Bool
  | s,prior,rest,[] => decide (rest = []) && sample user writer opened s prior sync fd path
  | s,prior,rest,x::xs =>
    sample user writer opened s prior x.gap x.chunk.fd x.chunk.path &&
    decide (0 < x.chunk.bytes.length ∧ x.chunk.bytes.length ≤ rest.length ∧
      x.chunk.bytes = rest.take x.chunk.bytes.length) &&
    loop user writer opened sync fd path (run user s (x.actions user writer))
      (prior ++ x.chunk.bytes) (rest.drop x.chunk.bytes.length) xs

/-- Validate the supplied initial post-fchmod state as a fresh,
    empty regular object. The implementation only takes fstat here.
    Repeating its stamp does not assume a separate initial path read. -/
def check (user writer : Nat) (key : String) (log : Log) :=
  sample user writer log.initial (fresh user writer 1) [] ⟨[],[],[]⟩ log.initial log.initial &&
  loop user writer log.initial log.sync log.fd log.path (fresh user writer 1) [] (content key) log.rounds

def data (xs : List Round) := (xs.map Round.chunk).flatMap Chunk.bytes

def Observed (user writer : Nat) (opened : Stamp) (sync : Gap) (fd path : Stamp)
    (s : File) (prior : Bytes) (xs : List Round) :=
  (∀ first r rest, xs = first ++ r :: rest →
    Aligned user writer opened (run user s (first.flatMap (Round.actions user writer)))
      (prior ++ data first) r.gap r.chunk.fd r.chunk.path) ∧
  Aligned user writer opened (run user s (xs.flatMap (Round.actions user writer)))
    (prior ++ data xs) sync fd path

theorem replay (accepted : loop user writer opened g fd path s writtenSoFar remaining xs = true) :
    Writes user opened writtenSoFar.length remaining (xs.map Round.chunk) ∧
    Observed user writer opened g fd path s writtenSoFar xs := by
  induction xs generalizing s writtenSoFar remaining with
  | nil =>
    simp only [loop,Bool.and_eq_true,decide_eq_true_eq,sample_iff] at accepted
    obtain ⟨rfl,ok⟩ := accepted
    exact ⟨.empty _,fun _ _ _ bad => by simp at bad,by simpa [data,run] using ok⟩
  | cons r rs ih =>
    simp only [loop,Bool.and_eq_true,sample_iff,decide_eq_true_eq] at accepted
    obtain ⟨⟨ok,pos,le,eq⟩,pass⟩ := accepted
    obtain ⟨writes,each,last⟩ := ih pass
    refine ⟨?_,?_,?_⟩
    · rw [List.length_append] at writes
      have one := Writes.step ok.1 pos le writes
      have same : Chunk.mk r.chunk.fd r.chunk.path (remaining.take r.chunk.bytes.length) =
          r.chunk := by rw [← eq]
      rw [same] at one
      exact one
    · intro early item rest split
      cases early with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj split
        simpa [data,run] using ok
      | cons y ys =>
        obtain ⟨rfl,tail⟩ := List.cons.inj split
        simpa only [List.flatMap_cons,FileCustody.run_append,data,List.map_cons,List.append_assoc]
          using each ys item rest tail
    · simpa only [List.flatMap_cons,FileCustody.run_append,data,List.map_cons,List.append_assoc]
        using last

theorem tail {r : Round} {rs : List Round} (h : Observed user writer opened g fd path s writtenSoFar (r :: rs)) :
    Observed user writer opened g fd path (run user s (r.actions user writer))
      (writtenSoFar ++ r.chunk.bytes) rs := by
  constructor
  · intro first item remaining cut
    simpa only [List.flatMap_cons,FileCustody.run_append,data,List.map_cons,List.append_assoc]
      using h.1 (r::first) item remaining (congrArg (List.cons r) cut)
  · simpa only [List.flatMap_cons,FileCustody.run_append,data,List.map_cons,List.append_assoc]
      using h.2

theorem complete (writes : Writes user opened writtenSoFar.length remaining (xs.map Round.chunk))
    (observed : Observed user writer opened g fd path s writtenSoFar xs) :
    loop user writer opened g fd path s writtenSoFar remaining xs = true := by
  induction xs generalizing s writtenSoFar remaining with
  | nil =>
    have eq := (ClientOutput.exact_writes writes).1.symm
    change remaining = [] at eq
    simp only [loop,eq,decide_true,Bool.true_and,sample_iff]
    simpa [run,data] using observed.2
  | cons r rs ih =>
    have current := observed.1 [] r rs rfl
    have next := tail observed
    simp only [loop,Bool.and_eq_true,decide_eq_true_eq,sample_iff]
    refine ⟨⟨by simpa [data,run] using current,?_⟩,ih ?_ next⟩
    · obtain ⟨gap,chunk⟩ := r
      cases chunk
      cases writes with
      | step _ pos fits _ =>
        simp [List.length_take,Nat.min_eq_left fits,pos,fits]
    · rw [List.length_append]
      obtain ⟨gap,chunk⟩ := r
      cases chunk
      cases writes with
      | step _ _ fits rest =>
        simpa only [List.length_take,Nat.min_eq_left fits] using rest

theorem projected (h : Observed user writer opened g fd path s writtenSoFar xs) :
    (xs.flatMap (Round.actions user writer)).filter (localAction user) =
      PrivateCleanup.writing user writer (xs.map Round.chunk) := by
  induction xs generalizing s writtenSoFar with
  | nil => rfl
  | cons r rs ih =>
    have start := h.1 [] r rs rfl
    have rest := tail h
    have localOnly : (r.actions user writer).filter (localAction user) =
        [.append ⟨user,writer⟩ r.chunk.bytes] := by
      rw [Round.actions,List.filter_append,start.2.1]
      simp [localAction]
    rw [List.flatMap_cons,List.filter_append,localOnly,ih rest]
    rfl

structure Verified (user writer : Nat) (key : String) (log : Log) : Prop where
  initial : outputCheck user 0 log.initial log.initial log.initial
  publication : Published user key log.file
  observations : Observed user writer log.initial log.sync log.fd log.path
    (fresh user writer 1) [] log.rounds
  history : Interleaved user writer log.file.chunks (log.events user writer)
  safe : Protected user writer (log.events user writer)
  final : ∃ links, run user (fresh user writer 1) (log.events user writer) =
    finished links (content key)

theorem verified (ok : check user writer key log = true) : Verified user writer key log := by
  obtain ⟨init,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨writes,observations⟩ := replay pass
  have done : data log.rounds = content key := (ClientOutput.exact_writes writes).1
  have publication : Published user key log.file :=
    ⟨writes,by simpa only [List.nil_append,done,Log.file] using observations.2.1⟩
  have history : Interleaved user writer log.file.chunks (log.events user writer) := by
    unfold Interleaved Log.events
    rw [List.filter_append,List.filter_append,List.filter_append,projected observations,
      observations.2.2.1]
    simp [localAction,PrivateStage.plan,PrivateCleanup.writing,Log.file]
  have complete := PrivateStage.exported publication history
  exact ⟨(sample_iff.mp init).1,publication,observations,history,complete.1,complete.2.1⟩

/-- The last path sample fixes exactly one link at its own cut. Replay
    the remaining gap instead of presuming that a name still exists. -/
theorem close (h : Verified user writer key log) :
    run user (fresh user writer 1) (log.events user writer) =
      run user (active user writer 1 (content key))
        (log.sync.later ++ [.close ⟨user,writer⟩]) := by
  have same : data log.rounds = content key := (KeyContinuity.emitted h.publication).1
  have last := h.observations.2.2.2.2
  rw [List.nil_append,same] at last
  unfold Log.events Gap.actions
  rw [FileCustody.run_append,FileCustody.run_append,FileCustody.run_append,
    FileCustody.run_append user _ [.link,.unlink],PrivateStage.publication,last,
    FileCustody.run_append user _ log.sync.later]

theorem stable (h : Verified user writer key log) (quiet : log.sync.later = []) :
    run user (fresh user writer 1) (log.events user writer) = finished 1 (content key) := by
  rw [close h,quiet]
  simp [run,FileCustody.step,FileCustody.Control.advance,finished,active,fresh]

theorem stored {p : SignerTimeline.Population} {j : Nat}
    {d : BrowserSubmission.Delivery (p.context j)} {a : KeyCustody.Staged}
    (inputs : KeyContinuity.Loaded a.decode a.production a.cli a.browser a.key d)
    (clock : KeyContinuity.SameClock a.cli a.browser)
    (same : a.file = log.file) (events : a.events = log.events a.user a.writer)
    (ok : check a.user a.writer a.key log = true) : KeyCustody.Stored (p.secret j) a := by
  have pass := verified ok
  exact KeyCustody.stored (p := p) (j := j) (d := d)
    ⟨inputs,clock,same.symm ▸ pass.publication,by rw [same,events]; exact pass.history⟩

theorem exact : check user writer key log = true ↔ Verified user writer key log := by
  refine ⟨verified,fun h => Bool.and_eq_true_iff.mpr ⟨sample_iff.mpr ?_,?_⟩⟩
  · exact ⟨h.initial,rfl,rfl,rfl⟩
  · exact complete (writtenSoFar := []) h.publication.1 h.observations

end SoraSwap.PrivateSamples
