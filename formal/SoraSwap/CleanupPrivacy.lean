/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StagePrivacy

/-!
Compare interrupted writes through the error handler. Cleanup acquires
a separate descriptor while the writer is still open. The OS outcome is
an input to the comparison. Assume the samples concern this object and
the one-link namespace remains stable during cleanup. Timing, causes of
errors and unobserved copies are outside this file observation.
-/
namespace SoraSwap.CleanupPrivacy
open FileCustody (Bytes Action Safe fresh run outline)
open PrivateStage (Partial Protected localAction active finished)
open PrivateCleanup (writing remove Removed)
open StagePrivacy (view sample)
open ClientOutput (Chunk)
open FileIdentity (Stamp)
open KeyContinuity (content)

variable {user writer cleaner offset : Nat} {initial : Stamp} {data replacement : Bytes}
  {chunks : List Chunk} {xs : List Action} {done other : Bool}

/-- Complete the failure path after publication with a distinct cleanup
    descriptor, then close the writer in the outer finally block. -/
def finish (user writer cleaner : Nat) (done : Bool) :=
  remove user cleaner done ++ [.close ⟨user,writer⟩]

structure Pending (user writer : Nat) (initial : Stamp) (data : Bytes)
    (chunks : List Chunk) (xs : List Action) : Prop where
  checked : Partial user initial 0 data chunks
  trace : xs.filter (localAction user) = writing user writer chunks
  stable : (run user (fresh user writer 1) xs).control.links = 1

theorem finish_safe (user writer cleaner : Nat) (done : Bool) :
    Safe user (finish user writer cleaner done) := by
  exact FileCustody.Safe.append.mpr ⟨PrivateCleanup.remove_safe user cleaner done,by simp [Safe,FileCustody.Guard]⟩

/-- The accepted chunks can stop at any offset, including after all bytes
    have been written. Only the length already written constrains replay. -/
theorem replacePrefix (h : Partial user initial offset data chunks)
    (enough : (chunks.flatMap Chunk.bytes).length ≤ replacement.length) :
    ∃ next, Partial user initial offset replacement next ∧ chunks.map sample = next.map sample := by
  induction h generalizing replacement with
  | stop => exact ⟨[],.stop _ _,rfl⟩
  | @wrote offset n buf fd path rest check pos le _ ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_take,Nat.min_eq_left le] at enough
    have fits : n ≤ replacement.length := by omega
    obtain ⟨next,ok,shape⟩ := ih (replacement := replacement.drop n) (by rw [List.length_drop]; omega)
    exact ⟨_,.wrote check pos fits ok,by simp [sample,shape,Nat.min_eq_left le,Nat.min_eq_left fits]⟩

theorem Pending.state (h : Pending user writer initial data chunks xs) :
    Safe user xs ∧ run user (fresh user writer 1) xs =
      active user writer 1 (chunks.flatMap Chunk.bytes) := by
  obtain ⟨safe,count,eq⟩ := PrivateCleanup.pending h.trace 1 []
  change run user (fresh user writer 1) xs = active user writer count (chunks.flatMap Chunk.bytes) at eq
  have one := h.stable
  rw [eq] at one
  change count = 1 at one
  subst count
  exact ⟨safe,eq⟩

theorem outcome (h : Pending user writer initial data chunks xs) (apart : writer ≠ cleaner)
    (done : Bool) :
    let all := xs ++ finish user writer cleaner done
    let last := run user (fresh user writer 1) all
    Protected user writer all ∧ last.data <+: data ∧
      last = finished (if done then 0 else 1) (chunks.flatMap Chunk.bytes) ∧
      (done = true → Removed user last) ∧ (done = false → FileCustody.Private user last) := by
  obtain ⟨safe,part,_,gone,kept⟩ := PrivateCleanup.failed h.checked h.trace h.stable apart done
  refine ⟨safe,part,?_,gone,fun no => (kept no).2⟩
  rw [FileCustody.run_append,h.state.2]
  exact PrivateCleanup.before_close apart _ _ _

/-- Keep the same external attempts, samples and write lengths. The same
    replacement works for either cleanup outcome at every fresh slot. -/
theorem replay (h : Pending user writer initial data chunks xs)
    (enough : (chunks.flatMap Chunk.bytes).length ≤ replacement.length) :
    ∃ next ys, Pending user writer initial replacement next ys ∧
      chunks.map sample = next.map sample ∧
      xs.filter (fun e => !localAction user e) = ys.filter (fun e => !localAction user e) ∧
      ∀ cleaner, writer ≠ cleaner → ∀ done,
        view user writer (xs ++ finish user writer cleaner done) =
          view user writer (ys ++ finish user writer cleaner done) := by
  obtain ⟨next,ok,shape⟩ := replacePrefix h.checked enough
  have actions : (xs.filter (localAction user)).map outline =
      (writing user writer next).map outline := by
    rw [h.trace]
    have copy := congrArg (List.map (fun s : Stamp × Stamp × Nat =>
      Action.append ⟨user,writer⟩ (List.replicate s.2.2 0))) shape
    simpa [writing,List.map_map,Function.comp_def,outline,sample] using copy
  obtain ⟨ys,trace,same,foreign⟩ := StagePrivacy.weave actions
  have left := h.state.1
  have right := (PrivateCleanup.pending trace 1 []).1
  have p := FileCustody.created (owner := user) (fd := writer) (links := 1)
  have observation := (FileCustody.independent p p left right rfl same).2
  have count := congrArg (fun pair => pair.1.links) observation
  refine ⟨next,ys,⟨ok,trace,count.symm.trans h.stable⟩,shape,foreign,?_⟩
  intro cleaner _ done
  have safe := finish_safe user writer cleaner done
  have both := FileCustody.independent p p (FileCustody.Safe.append.mpr ⟨left,safe⟩)
    (FileCustody.Safe.append.mpr ⟨right,safe⟩) rfl (by simp only [List.map_append,same])
  exact Prod.ext both.1 both.2

/-- The observer can tell whether the sole link survived and how many
    bytes were written. Unwritten bytes impose no additional constraint. -/
theorem equivalent (h : Pending user writer initial data chunks xs) (apart : writer ≠ cleaner) :
    (∃ next ys, Pending user writer initial replacement next ys ∧
      view user writer (xs ++ finish user writer cleaner done) =
        view user writer (ys ++ finish user writer cleaner other)) ↔
      done = other ∧ (chunks.flatMap Chunk.bytes).length ≤ replacement.length := by
  constructor
  · rintro ⟨next,ys,paired,equal⟩
    have last := congrArg Prod.snd equal
    change FileCustody.metadata (run user (fresh user writer 1) _) =
      FileCustody.metadata (run user (fresh user writer 1) _) at last
    rw [(outcome h apart done).2.2.1,(outcome paired apart other).2.2.1] at last
    obtain ⟨control,width⟩ := Prod.mk.inj last
    refine ⟨?_,Nat.le_trans (Nat.le_of_eq width) paired.checked.checked.1.length_le⟩
    cases done <;> cases other <;> simp [finished] at control ⊢
  · rintro ⟨rfl,enough⟩
    obtain ⟨next,ys,paired,_,_,same⟩ := replay h enough
    exact ⟨next,ys,paired,same cleaner apart _⟩

/-- A different canonical secret can replay a failed export through
    either branch while keeping every sampled write and external action. -/
theorem canonical (k t : SigningBoundary.Seed)
    (h : Pending user writer initial (content (PrivateRecord.text k)) chunks xs) :
    ∃ next ys, Pending user writer initial (content (PrivateRecord.text t)) next ys ∧
      chunks.map sample = next.map sample ∧
      xs.filter (fun e => !localAction user e) = ys.filter (fun e => !localAction user e) ∧
      ∀ cleaner, writer ≠ cleaner → ∀ done,
        view user writer (xs ++ finish user writer cleaner done) =
          view user writer (ys ++ finish user writer cleaner done) := by
  have width (v : SigningBoundary.Seed) : (content (PrivateRecord.text v)).length = 71 := by
    have eq := PrivateRecord.size v true
    rw [PrivateRecord.wire_eq] at eq
    exact eq
  apply replay h
  have bound := h.checked.checked.1.length_le
  rwa [width,← width k]

end SoraSwap.CleanupPrivacy
