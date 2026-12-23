/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateCleanup

/-!
Synthetic traces for one file with a two-byte payload. The first write
consumes one byte. Failure cleanup runs before the writer closes, while
cleanup after a successful return can reuse the writer's slot.
-/
namespace SoraSwap.CleanupExamples

open FileCustody (Action Bytes Handle File Safe Private fresh step run read Gone)
open PrivateStage (Partial Interleaved Protected localAction)
open PrivateCleanup (writing remove Removed)
open ClientCleanup.Projection (Sample single)
open ClientOutput (Chunk outputCheck)
open KeyContinuity (Export Published)

def stamp (size : Nat) : FileIdentity.Stamp := ⟨9,11,7,0,32768,384,1,size,0,0⟩
def sample (size ino : Nat) : Sample :=
  ⟨"fixture.d9.i" ++ toString ino,some (9,ino),stamp size,stamp size,stamp size⟩

def writer : Handle := ⟨7,3⟩
def other : Handle := ⟨8,3⟩
def start : File := fresh 7 3 1
def data : Bytes := [120,10]
def first : Chunk := ⟨stamp 0,stamp 0,[120]⟩
def second : Chunk := ⟨stamp 1,stamp 1,[10]⟩

theorem check (n : Nat) : outputCheck 7 n (stamp 0) (stamp n) (stamp n) := by
  simp [outputCheck,stamp]

theorem short : Partial 7 (stamp 0) 0 data [first] := by
  exact .wrote (n := 1) (check 0) (by decide) (by decide) (.stop ..)

def beginWrite : List Action := [.link,.unlink,.append writer [120]]
def interrupted (done : Bool) := beginWrite ++ (remove 7 4 done ++ [.close writer])

theorem removed :
    single 7 (sample 1 11) = true ∧ Protected 7 3 (interrupted true) ∧
    run 7 start (interrupted true) = PrivateStage.finished 0 [120] ∧
    Removed 7 (run 7 start (interrupted true)) := by
  have trace : beginWrite.filter (localAction 7) = writing 7 3 [first] := rfl
  obtain ⟨safe,_,_,gone,_⟩ := PrivateCleanup.failed short trace rfl (by decide : 3 ≠ 4) true
  exact ⟨rfl,safe,rfl,gone rfl⟩

theorem refused :
    single 7 (sample 1 12) = false ∧ Protected 7 3 (interrupted false) ∧
    run 7 start (interrupted false) = PrivateStage.finished 1 [120] ∧
    Private 7 (run 7 start (interrupted false)) ∧
    read (run 7 start (interrupted false)) other 0 2 = none := by
  have trace : beginWrite.filter (localAction 7) = writing 7 3 [first] := rfl
  obtain ⟨safe,_,_,_,left⟩ := PrivateCleanup.failed short trace rfl (by decide : 3 ≠ 4) false
  have kept := (left rfl).2
  exact ⟨rfl,safe,rfl,kept,(kept.foreign (h := other) (by decide)).2.1 0 2⟩

def output : Export := ⟨stamp 0,[first,second],stamp 2,stamp 2⟩

theorem published : Published 7 "x" output := by
  change ClientOutput.Writes 7 (stamp 0) 0 data [first,second] ∧
    outputCheck 7 2 (stamp 0) (stamp 2) (stamp 2)
  exact ⟨.step (n := 1) (check 0) (by decide) (by decide)
    (.step (n := 1) (check 1) (by decide) (by decide) (.empty _)),check 2⟩

def completed : List Action :=
  beginWrite ++ [.acquire other false,.read other 0 2,.append other [99],
    .append writer [10],.close writer]

theorem protected_output :
    let now := run 7 start beginWrite
    let all := completed ++ remove 7 3 true
    step 7 now (.acquire other false) = now ∧ read now other 0 2 = none ∧
    step 7 now (.append other [99]) = now ∧ Protected 7 3 all ∧
    (run 7 start all).data = data ∧ Removed 7 (run 7 start all) := by
  have trace : Interleaved 7 3 output.chunks completed := rfl
  obtain ⟨safe,_,bytes,gone⟩ := PrivateCleanup.cleaned published trace
    (sample := sample 2 11) rfl ⟨rfl,rfl⟩ rfl 3
  obtain ⟨denied,unchanged,blocked⟩ := (safe beginWrite
    ([.acquire other false,.read other 0 2,.append other [99],.append writer [10],.close writer] ++
      remove 7 3 true) rfl).2 other (by decide)
  exact ⟨blocked false,denied 0 2,unchanged [99],safe,bytes,gone⟩

/-- A transient owner permission change can give another user a handle on
    the empty object. Restoring 0600 before writing and removing the last
    link afterward do not revoke that handle in the file model. -/
def changed : List Action :=
  [.chmod 7 388,.acquire other false,.chmod 7 384,.append writer data,.close writer,.unlink]

theorem stability_needed :
    let last := run 7 start changed
    ¬ Safe 7 changed ∧ ¬ Protected 7 3 changed ∧
    last.control.mode = 384 ∧ last.control.links = 0 ∧ last.control.handles = [other] ∧
    read last other 0 2 = some data ∧ Gone (step 7 last (.close other)) := by
  refine ⟨?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro safe
    have mode := safe (.chmod 7 388) (.head _) rfl
    exact (by decide : FileCustody.rights 388 1 ≠ 0) mode.2
  · intro safe
    have denied := ((safe changed [] (List.append_nil _).symm).2 other (by decide)).1 0 2
    have impossible : some data = none := denied
    contradiction

end SoraSwap.CleanupExamples
