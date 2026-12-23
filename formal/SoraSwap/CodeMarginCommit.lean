/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPosting
import SoraSwap.CodeMarginRuntime

/-! The live invocation with independent replies and checked file has
exactly the projected success, committed account and ordered payments. -/
namespace SoraSwap.CodeMarginCommit
open CodeMarginHistory (Attempt role permitted payment packet)
open CodeMarginSelect (input)
open CodeMarginRuntime (preview)
open CodeMarginPosting (planned post)
open CodeMarginExecution (Proposal)
open MarginExecution (Config State)
open CodePolicy (Loaded)

variable {n k : Nat}

/-- Presence bits affect the path and trace even where the stored and
default numerics coincide. Routing supplies them from the actual maps. -/
structure Presence where
  configured : Bool
  stored : Bool
  explicit : Bool

def proposal (file : CodeImage.File) (flags : Presence) (c : Config n) (s : State n k)
    (a : Attempt n k) :=
  if a.granted (role a.method) then
    preview file (input c s a flags.configured flags.stored flags.explicit)
  else none

def execute (file : CodeImage.File) (flags : Presence) (c : Config n) (s : State n k)
    (a : Attempt n k) :=
  (proposal file flags c s a).bind (post s a)

def posted (file : CodeImage.File) (flags : Presence) (c : Config n) (s : State n k)
    (a : Attempt n k) :=
  if (execute file flags c s a).isSome then
    ((proposal file flags c s a).map (·.ops)).getD [] else []

variable {x : Loaded} {c : Config n} {s t : State n k} {a : Attempt n k} {flags : Presence}

theorem proposed (ok : CodeMarginImage.Checked x) :
    proposal x.file flags c s a = planned c s a := by
  rw [proposal,CodeMarginRuntime.planned ok,CodeMarginPosting.identical]

theorem applied (ok : CodeMarginImage.Checked x) :
    execute x.file flags c s a = CodeMarginHistory.execute c s a := by
  rw [execute,proposed ok,CodeMarginPosting.saved]

theorem effects (ok : CodeMarginImage.Checked x) (hit : execute x.file flags c s a = some t) :
    permitted s a = true ∧ ∃ p, proposal x.file flags c s a = some p ∧
      p.ops = packet c s a ∧ Ledger.run a.auth s.ledger p.ops = some t.ledger ∧
      post s a p = some t := by
  obtain ⟨p,got,paid⟩ := Option.bind_eq_some_iff.mp hit
  have eq := (proposed (flags := flags) ok).symm.trans got
  obtain ⟨grant,ops,_⟩ := CodeMarginPosting.effects _ _ _ eq
  rw [applied ok] at hit
  exact ⟨grant,p,got,ops,ops.symm ▸ CodeMarginHistory.successful hit,paid⟩

theorem packets (ok : CodeMarginImage.Checked x) :
    posted x.file flags c s a = CodeMarginHistory.posted c s a := by
  unfold posted CodeMarginHistory.posted
  rw [← applied (flags := flags) ok]
  cases hit : execute x.file flags c s a with
  | none => rfl
  | some t =>
    obtain ⟨_,p,got,eq,_⟩ := effects ok hit
    rw [got,← eq]
    rfl

theorem rejected (ok : CodeMarginImage.Checked x)
    (failed : CodeMarginHistory.execute c s a = none) :
    (execute x.file flags c s a).getD s = s ∧ posted x.file flags c s a = [] := by
  rw [applied ok,packets ok,CodeMarginHistory.posted,failed]
  exact ⟨rfl,rfl⟩

end SoraSwap.CodeMarginCommit
