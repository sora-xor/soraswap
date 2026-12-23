/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginReceipt
import SoraSwap.Privacy

/-! The observer sees a masked transcript and the admission bit. -/
namespace SoraSwap.CodeMarginPrivacy
open CodeMarginSelect (Frame input)
open CodeMarginMask (mask projected limited)
open CodeMarginReceipt (report)
open CodeMarginPublic (effects values resolve)
open CodeMarginHistory (Attempt role)
open CodeMarginCommit (execute Presence)
open MarginExecution (Config State)
open CodePolicy (Loaded)

variable {n m : Nat} {x : Loaded} {f : Frame n}

theorem disclosure (ok : CodeMarginImage.Checked x) :
    report x.file f = projected (mask f) := by
  rw [limited]
  simp [report,projected,CodeMarginRuntime.actual ok,CodeMarginRuntime.planned ok]

theorem independent (ok : CodeMarginImage.Checked x)
    (frames : Privacy.Secrets → Frame n)
    (same : ∀ i j, mask (frames i) = mask (frames j)) :
    ∀ i j, report x.file (frames i) = report x.file (frames j) := by
  intro i j
  rw [disclosure ok,disclosure ok,same i j]

def source (flags : Presence) (c : Config n) (s : State n m) (a : Attempt n m) :=
  input c s a flags.configured flags.stored flags.explicit

def observe (file : CodeImage.File) (flags : Presence) (c : Config n) (s : State n m)
    (a : Attempt n m) :=
  (if a.granted (role a.method) then report file (source flags c s a) else none,
   (execute file flags c s a).isSome)

theorem admission {s t : State n m} {a b : Attempt n m} {d g : Presence} {c v : Config n}
    (ok : CodeMarginImage.Checked x)
    (grant : a.granted (role a.method) = b.granted (role b.method))
    (same : mask (source d c s a) = mask (source g v t b)) :
    observe x.file d c s a = observe x.file g v t b ↔
      (execute x.file d c s a).isSome = (execute x.file g v t b).isSome := by
  simp only [observe,grant,disclosure ok,same,Prod.mk.injEq,true_and]

end SoraSwap.CodeMarginPrivacy
