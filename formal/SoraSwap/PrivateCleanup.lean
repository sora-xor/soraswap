/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateStage

/-!
Publication and cleanup of a generated key file. Assume the last
sample corresponds to this object, completed OS actions and a stable
namespace between the final cleanup check and unlink. The branch
without unlink covers refusal and a failed attempt without effects.
No secure deletion or byte overwriting is assumed.
-/
namespace SoraSwap.PrivateCleanup
open FileCustody (Action Bytes File Guard Private Safe Gone run step fresh read)
open PrivateStage (localAction active finished Interleaved Partial Protected)
open ClientCleanup.Projection (Sample single)
open ClientOutput (Chunk)
open KeyContinuity (Published Export content written)

variable {owner writer cleaner : Nat} {xs : List Action} {chunks : List Chunk}
  {data : Bytes} {sample : Sample} {out : Export} {key : String}

def writing (owner writer : Nat) (chunks : List Chunk) :=
  chunks.map fun c => Action.append ⟨owner,writer⟩ c.bytes

theorem pending (h : xs.filter (localAction owner) = writing owner writer chunks)
    (links : Nat) (before : Bytes) :
    Safe owner xs ∧ ∃ count, run owner (active owner writer links before) xs =
      active owner writer count (before ++ chunks.flatMap Chunk.bytes) := by
  induction xs generalizing chunks before links with
  | nil =>
    simp [writing] at h
    subst chunks
    exact ⟨by simp [Safe],links,by simp [run]⟩
  | cons e rest ih =>
    have p : Private owner (active owner writer links before) :=
      FileCustody.created (owner := owner) (fd := writer) (links := links)
    cases a : localAction owner e with
    | false =>
      obtain ⟨guard,count,same⟩ := PrivateStage.background a p
      obtain ⟨safe,last,result⟩ := ih (by simpa [a] using h) count before
      refine ⟨List.forall_mem_cons.mpr ⟨guard,safe⟩,last,?_⟩
      rw [show run owner _ (e :: rest) =
        run owner (step owner (active owner writer links before) e) rest from rfl,same]
      exact result
    | true =>
      cases chunks with
      | nil => simp [a,writing] at h
      | cons c cs =>
        simp only [List.filter_cons,a,↓reduceIte,writing,List.map_cons,List.cons.injEq] at h
        obtain ⟨rfl,tail⟩ := h
        have first : step owner (active owner writer links before) (.append ⟨owner,writer⟩ c.bytes) =
            active owner writer links (before ++ c.bytes) := by
          simp [step,active,fresh,FileCustody.Control.advance]
        obtain ⟨safe,last,result⟩ := ih tail links (before ++ c.bytes)
        refine ⟨List.forall_mem_cons.mpr ⟨trivial,safe⟩,last,?_⟩
        rw [show run owner _ (_ :: rest) =
          run owner (step owner (active owner writer links before) (.append ⟨owner,writer⟩ c.bytes)) rest
          from rfl,first,result]
        simp

/-- An open for identity checks, possible unlink, then close in finally. -/
def remove (owner fd : Nat) (unlinked : Bool) : List Action :=
  [.acquire ⟨owner,fd⟩ false] ++ (if unlinked then [.unlink] else []) ++ [.close ⟨owner,fd⟩]

theorem remove_safe (owner fd : Nat) (done : Bool) : Safe owner (remove owner fd done) := by
  cases done <;> simp [remove,Safe,Guard]

theorem after_close (owner cleaner : Nat) (data : Bytes) (done : Bool) :
    run owner (finished 1 data) (remove owner cleaner done) =
      finished (if done then 0 else 1) data := by
  cases done <;> simp [run,remove,step,finished,FileCustody.Control.advance,FileCustody.allowed,
    FileCustody.rights]

theorem before_close (other : writer ≠ cleaner) (owner : Nat) (data : Bytes) (done : Bool) :
    run owner (active owner writer 1 data)
      (remove owner cleaner done ++ [.close ⟨owner,writer⟩]) =
      finished (if done then 0 else 1) data := by
  cases done <;> simp [run,remove,step,active,finished,fresh,FileCustody.Control.advance,
    FileCustody.allowed,FileCustody.rights,other]

theorem guarded (safe : Safe owner xs) (writer : Nat) : Protected owner writer xs := by
  intro l r loc
  have p := FileCustody.created (owner := owner) (fd := writer) (links := 1)
  have before := p.history (FileCustody.Safe.append.mp (loc ▸ safe)).1
  exact ⟨before,fun _ other => (before.foreign other).2⟩

def Removed (owner : Nat) (s : File) :=
  Gone s ∧ ∀ ys, Gone (run owner s ys) ∧ (run owner s ys).data = s.data ∧
    ∀ h i n, read (run owner s ys) h i n = none

theorem removed (owner : Nat) (data : Bytes) : Removed owner (finished 0 data) := by
  have h : Gone (finished 0 data) := ⟨rfl,rfl⟩
  exact ⟨h,h.later owner⟩

/-- After a published return, check the actual unlink sample against the
    file, including the suffix. The opened slot may reuse the writer's. -/
theorem cleaned (ok : Published owner key out) (trace : Interleaved owner writer out.chunks xs)
    (accepted : single owner sample = true)
    (identity : sample.after.dev = out.initial.dev ∧ sample.after.ino = out.initial.ino)
    (links : (run owner (fresh owner writer 1) xs).control.links = sample.after.nlink)
    (cleaner : Nat) :
    let all := xs ++ remove owner cleaner true
    let last := run owner (fresh owner writer 1) all
    Protected owner writer all ∧ sample.suffix = some (out.initial.dev,out.initial.ino) ∧
      last.data = content key ∧ Removed owner last := by
  obtain ⟨_,_,suffix,_,_,one,_⟩ := ClientCleanup.single_iff.mp accepted
  obtain ⟨_,⟨count,endState⟩,_⟩ := PrivateStage.exported ok trace
  have same : count = 1 := by rw [endState] at links; exact links.trans one
  subst count
  have safe := (PrivateStage.completed trace 1 []).1
  refine ⟨guarded (FileCustody.Safe.append.mpr ⟨safe,remove_safe owner cleaner true⟩) _,?_,?_⟩
  · rw [suffix,identity.1,identity.2]
  · rw [FileCustody.run_append,endState,after_close]
    exact ⟨rfl,removed ..⟩

/-- Once writes begin the original temporary link has already gone.
    On error the CLI tries to remove the published link while the writer
    is still open. If cleanup fails a private prefix can remain. -/
theorem failed {initial : FileIdentity.Stamp}
    (partialWrite : Partial owner initial 0 data chunks)
    (trace : xs.filter (localAction owner) = writing owner writer chunks)
    (stable : (run owner (fresh owner writer 1) xs).control.links = 1)
    (other : writer ≠ cleaner) (done : Bool) :
    let all := xs ++ (remove owner cleaner done ++ [.close ⟨owner,writer⟩])
    let last := run owner (fresh owner writer 1) all
    Protected owner writer all ∧ last.data <+: data ∧ last.control.handles = [] ∧
      (done = true → Removed owner last) ∧
      (done = false → last.control.links = 1 ∧ Private owner last) := by
  obtain ⟨safe,count,state⟩ := pending trace 1 []
  change run owner (fresh owner writer 1) xs = active owner writer count (chunks.flatMap Chunk.bytes) at state
  rw [state] at stable
  change count = 1 at stable
  subst count
  refine ⟨guarded (FileCustody.Safe.append.mpr ⟨safe,FileCustody.Safe.append.mpr
    ⟨remove_safe owner cleaner done,by simp [Safe,Guard]⟩⟩) _,?_⟩
  rw [FileCustody.run_append,state,before_close other]
  refine ⟨partialWrite.checked.1,rfl,?_,?_⟩
  · rintro rfl
    exact removed ..
  · rintro rfl
    exact ⟨rfl,(FileCustody.created (owner := owner) (fd := writer) (links := 1)).1,by simp [finished]⟩

end SoraSwap.PrivateCleanup
