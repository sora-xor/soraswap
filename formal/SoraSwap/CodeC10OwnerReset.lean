/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerOutput
import SoraSwap.CodeC10FrameTree
import SoraSwap.CodeC10ArgumentIsolation

/-! Reset OUTPUT on program load. Neither browser argument loading nor
synchronous argument installation (including a trailing flag word)
can change this cleared area. -/
namespace SoraSwap.CodeC10OwnerReset
open CodeC10Region (Memory inside)
open CodeC10OwnerCursor (output)
open CodeC10OwnerOutput (Cleared)
open CodeC10ArgumentHeap (Cursor Valid Output scatter Owned)
open CodeC10ArgumentStart (room start results memory)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentPrivacy (Replaced Agree)
open NoritoChecksum (Bytes)

def reset (m : Memory) : Memory := fun i => if inside output i then 0 else m i

variable {c : Cursor} {m l : Memory} {xs : List Bytes} {o : Output} {count : Nat}
  {t : CodeC10ChildCapture.Tape} {e : Seed}

theorem cleared (m : Memory) : Cleared (reset m) := by
  intro i h
  simp only [reset,h,ite_true]

theorem scatterClear (zero : Cleared m) (ok : Valid c) (go : scatter c m xs = some o) :
    Cleared o.mem := by
  have hi := (CodeC10ArgumentHeap.packed ok go).valid
  intro i cell
  refine (CodeC10ArgumentHeap.untouched ok go ?_).trans (zero i cell)
  have lo : 0x210000 ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp cell).1
  unfold Valid at hi
  unfold Owned
  omega

theorem wordsClear (zero : Cleared o.mem) (ok : room o count) : Cleared (memory o) := by
  intro i cell
  refine (CodeC10ArgumentWords.outside _ _ _ i (.inr ?_)).trans (zero _ cell)
  have lo : 0x210000 ≤ i := of_decide_eq_true (Bool.and_eq_true_iff.mp cell).1
  unfold room results at ok
  unfold start
  split <;> omega

theorem browser (zero : Cleared m) (go : CodeC10ArgumentStart.install c m xs count = some o) :
    Cleared (memory o) := by
  obtain ⟨ok,scattered,fits⟩ := CodeC10ArgumentStart.accepted.mp go
  exact wordsClear (scatterClear zero ok scattered) fits

theorem child (zero : Cleared m) (go : CodeC10ChildInstall.install c m t count = some o) :
    Cleared (memory o) := by
  obtain ⟨ok,z,scattered,rfl,fits⟩ := CodeC10ChildInstall.accepted.mp go
  exact wordsClear (scatterClear (o := z) zero ok scattered) fits

theorem agreed (same : Agree o count xs m l) : Agree o count xs (reset m) (reset l) := by
  intro i lt free other
  simp only [reset,same i lt free other]

theorem related (same : CodeC10ChildPrivacy.Safe e l) :
    CodeC10ChildPrivacy.Safe {e with mem := reset e.mem} (reset l) := by
  intro s d tape out kind found typed placed
  obtain ⟨z,go,words,cursor,_⟩ := CodeC10ChildPrivacy.aligned placed e.mem
  have eq := agreed (same s d tape z kind found typed go)
  simpa only [Agree,Replaced,results,start,words,cursor] using eq

theorem root {p : IdSyntax.Profile} {chain : UInt16} {n : Nat}
    {pop : SignerTimeline.Population} {users : MultiSigner.Directory}
    {s : Ledger.State n} {steps : List (MultiSigner.Step pop n)}
    (same : CodeC10ArgumentIsolation.Safe p chain users e s steps l) :
    CodeC10ArgumentIsolation.Safe p chain users {e with mem := reset e.mem} s steps (reset l) := by
  intro payload call picked parsed shape out lookup inst
  obtain ⟨valid,go,fits⟩ := CodeC10ArgumentStart.accepted.mp inst
  obtain ⟨prev,placed,words,cursor,_⟩ := CodeC10ArgumentHeap.replace go e.mem
  have before : CodeC10ArgumentStart.install e.cursor e.mem
      (CodeC10ArgumentRecord.rows call.arguments) shape.results = some prev := by
    exact CodeC10ArgumentStart.accepted.mpr
      ⟨valid,placed,by simpa only [room,results,words,cursor] using fits⟩
  have eq := agreed (same payload call picked parsed shape prev lookup before)
  simpa only [Agree,Replaced,results,start,words,cursor] using eq

end SoraSwap.CodeC10OwnerReset
