/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPrepare
import SoraSwap.CodeC10TargetFlow

/-!
Relate every reached auction transfer call to the actual suffix of the
execution history. The distance certificate rules out branches, calls
and saved continuations entering the interior of a setup sequence.
-/
namespace SoraSwap.CodeEpochWindows
open CodeEpochPrepare (Route site width before initialized observe events)
open CodeEpochBlocks (Action owner load)
open CodeC10Image (text)
open CodeC10Policy (Loaded)
open CodeC10TargetFlow (Sequential History)
open CodePassage (Marks distance)
open CodeEpochMachine (Host)

def addRoute (packed : Nat) (r : Route) : Nat :=
  (List.range (width r + 1)).foldl (fun acc d =>
    acc + (d <<< ((site r - width r + d) * 5))) packed

def marks : Marks := ⟨CodeEpochPrepare.all.foldl addRoute 0,0,[]⟩

def scan (x : Loaded) :=
  x.file.owner != owner || CodeC10TargetFlow.check (text x.file) marks 13

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem endpoint (r : Route) : distance marks (site r) = width r := by
  cases r <;> decide +kernel

theorem clear (m : Action) : distance marks ((CodeEpochImage.root m).address / 4) = 0 := by
  cases m <;> decide +kernel

structure Checked (x : Loaded) : Prop where
  image : CodeEpochImage.Checked x
  edges : CodeC10TargetFlow.Checked (text x.file) marks

theorem verified {files : List Loaded} {bundle : List AssetAccess.Entry}
    (ok : CodeEpochImage.Bundle files bundle) (check : files.all scan = true) :
    ∀ x ∈ files, x.file.owner = owner → Checked x := by
  intro x mem name
  have pass := List.all_eq_true.mp check x mem
  simp only [scan,name,bne_self_eq_false,Bool.false_or] at pass
  exact ⟨ok.all x mem name,CodeC10TargetFlow.checked pass⟩

variable {x : Loaded} {s : CodeFlow.State} {prior : List Nat} {m : Action}

theorem passage (ok : Checked x)
    (ran : History (text x.file) ((CodeEpochImage.root m).address / 4) s prior)
    (hit : s.pc ∈ CodeEpochMove.calls (load x.file)) :
    ∃ r, s.pc = site r ∧
      Sequential (text x.file) ((CodeEpochImage.root m).address / 4) s.pc (width r) prior := by
  rw [CodeEpochPrepare.inventory ok.image,List.mem_map] at hit
  obtain ⟨r,_,atSite⟩ := hit
  have live := (ok.image.declared m).live
  have prev := (CodeC10TargetFlow.straight ok.edges
    (CodeC10TargetFlow.bounded ok.edges live) (clear m) ran).1
  rw [← atSite,endpoint] at prev
  exact ⟨r,atSite.symm,by rwa [← atSite]⟩

theorem caller (ok : Checked x)
    (ran : History (text x.file) ((CodeEpochImage.root m).address / 4) s prior)
    (hit : s.pc ∈ CodeEpochMove.calls (load x.file)) :
    ∃ r, s.pc = site r ∧
      Sequential (text x.file) ((CodeEpochImage.root m).address / 4) s.pc (width r) prior ∧
      ∀ h : Host, h (.lookup (.lit 28)) = some true →
        (r ≠ .submit → h (.lookup (.lit (CodeEpochPrepare.field r))) = some true) →
        observe (load x.file) r h = some (s.pc + 1,events r) := by
  obtain ⟨r,eq,path⟩ := passage ok ran hit
  exact ⟨r,eq,path,fun _ vault coin => by rw [eq]; exact CodeEpochPrepare.actual ok.image r vault coin⟩

end SoraSwap.CodeEpochWindows
