/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10HookPrivacy
import NativeC10RegistryExample
import NativeC10AuthorityExample

/-!
Physical lifecycle paths for the two published Iroha addresses. The
separate synthetic example uses the SALE handler queue under a lifecycle
root and compares publication with final authorization failure.
-/
namespace SoraSwap.NativeC10HookExample
open NativeC10Hook (key Storage atStep host select commit)
open NativeC10Lifecycle (Marker)
open NativeC10Completion (Hook Outcome run erase)
open NativeC10Identity (Snapshot World)
open NativeC10Authority (Invocation Directory context)
open NativeC10Grants (Request)
open NativeC10Live (Observe Audited)
open NativeC10AuthorityExample (live grants invocation root child directory evidence simplify)
open NativeC10Example (batch domains handled)
open NativeC10Host.Example (layout)
open NativeProgramExample (opening burned)
open NativeC10AddressExample (universal spaceNine)

set_option maxRecDepth 16384
set_option maxHeartbeats 6000000

def firstPath := "lc/afedf3f505b2bbd527e6f1445211c4af67769d8c45c8db5ed118b79daf268735"
def secondPath := "lc/2ced40cb5ee7682d01b80197778aedb0cb3f3f0c1c8374ffb4ef361612a25d35"

theorem paths :
    key universal = firstPath ∧ key spaceNine = secondPath ∧ firstPath ≠ secondPath := by
  decide +kernel

def start : Snapshot := {root with auth := .runtimeLifecycle}

def hooks : Directory where
  frame j := if j = 40 then some (context start ⟨0⟩) else directory.frame j
  grant j := if j = 17 then some [start] else if j = 18 then some [start,child] else none

def call : Invocation :=
  {invocation with
    root := start
    directory := hooks
    catalog := [⟨"factory","launch",12,.hajimari,.runtimeLifecycle⟩,
      ⟨"warehouse","redeem",56,.kotoage,.permission "AssetOps"⟩]}

def granted : World :=
  {live with grants := {grants with direct := fun a => if a.id = 9 then some [(Request.lifecycle "sale" "launch").token] else grants.direct a}}

def read : Observe := fun _ _ => granted

def marker : Marker := .hajimari 70 101

def states : NativeC10Registry.Capture := fun _ _ =>
  {NativeC10RegistryExample.sample ⟨0⟩ with markers := fun _ => marker}

def hook : Hook := ⟨key "sale",.hajimari,101,marker⟩

def db : Storage where
  markers _ _ _ := marker
  stored _ _ _ := none
  durable _ _ := true
  overlay _ := none
  added _ _ _ _ := none
  wellTyped _ _ := false
  publish _ _ := true

theorem chosen : select call read states opening = some hook := by
  rfl

theorem audited :
    Audited call read (NativeC10Gate.gate call evidence) layout domains opening batch
      (NativeProgramExample.calls 1) NativeProgramExample.rows (burned 1) := by
  apply (NativeC10Live.verified handled).mp
  unfold NativeC10Live.verify read
  rw [simplify handled call (fun _ => granted) evidence]
  decide +kernel

def late : Storage := {db with durable := fun j _ => j != 4}

theorem published :
    commit call read states db layout domains opening .success batch =
      (burned 1,erase hook (db.markers 4 (burned 1)),
        some (NativeEffects.trace (NativeDirect.segments NativeProgramExample.rows))) := by
  apply NativeC10Hook.settled handled chosen
  apply (NativeC10Hook.completed audited).mpr
  refine ⟨rfl,rfl,⟨rfl,rfl,?_,rfl,rfl⟩,⟨rfl,rfl,?_,rfl,rfl⟩,rfl,rfl⟩
  · exact audited.initial
  · change NativeC10Authority.rootValid call (read batch.length (burned 1)) = true
    simpa only [Nat.zero_add] using audited.each.final

theorem lastFailure :
    commit call read states late layout domains opening .success batch =
      (opening,late.markers 0 opening,none) := by
  apply NativeC10Hook.refused
  refine .inr ⟨hook,chosen,?_⟩
  cases eq : run (host call read late layout domains) hook .success
      (atStep call read late 0 opening) batch with
  | none => rfl
  | some out =>
    obtain ⟨_,_,_,last,_⟩ := (NativeC10Hook.completed audited).mp eq
    exact (Bool.false_ne_true last.overlay).elim

end SoraSwap.NativeC10HookExample
