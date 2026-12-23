/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackState
import SoraSwap.CodeC10RollbackReplay
import SoraSwap.CodeC10JournalChecks

/-! Synthetic state, host and nested receipt regressions. Reuse the
two-account register frames and prices from the queue checks. -/
namespace SoraSwap.CodeC10RollbackChecks
open CodeC10RollbackHost (Outcome returned outcome finished finish root)
open CodeC10RollbackState (State Script beginFrame close)
open CodeC10Queue (Queue lookup push empty)
open CodeC10HostQueue (Effect change stamp)
open CodeC10RollbackReplay (Plan run)
open CodeC10JournalChecks (queue config register mint move burn fees catalog)

private def before : State Nat Nat Nat :=
  ⟨fun k => if k = 1 then ⟨some (some [7]),some 11⟩ else ⟨none,none⟩,
    fun k => k == "old",[0]⟩

private def erase : Script Nat Nat Nat :=
  .stage (.update 1 none 33) <|
  .stage (.update 2 (some [9]) 44) <|
  .stage (.insert "old") <|
  .stage (.insert "parent") <|
  .stage (.insert "child") <|
  .stage (.record 2) .endFrame

private def edits (how : Outcome) : Script Nat Nat Nat :=
  .stage (.update 1 (some [8]) 22) <|
  .stage (.insert "parent") <|
  .stage (.record 1) <|
  .child how erase (.stage (.record 3) .endFrame)

private def after (inner outer : Outcome) :=
  let (s,f) := CodeC10RollbackState.run (edits inner) before
  close outer (f (beginFrame before)) s

private def inspect (s : State Nat Nat Nat) :=
  ((s.cells 1).overlay,(s.cells 1).authorization,(s.cells 2).overlay,
    (s.cells 2).authorization,s.keys "old",s.keys "parent",s.keys "child",s.writes)

theorem deletionCommitted :
    inspect (after .commit .commit) =
      (some none,some 33,some (some [9]),some 44,true,true,true,[0,1,2,3]) := by
  rfl

theorem deletionReverted :
    inspect (after .preserveReads .commit) =
      (some (some [8]),some 22,none,none,true,true,false,[0,1,3]) ∧
    inspect (after .rollbackAll .commit) = inspect (after .preserveReads .commit) := by
  exact ⟨rfl,rfl⟩

theorem ancestorReverted :
    inspect (after .commit .rollbackAll) =
      (some (some [7]),some 11,none,none,true,false,false,[0]) ∧
    inspect (after .preserveReads .rollbackAll) = inspect before ∧
    inspect (after .commit .preserveReads) = inspect before := by
  exact ⟨rfl,rfl,rfl⟩

-- A child-only write is logged at every depth even if the child is reverted.
theorem journalSurvives :
    let j := (CodeC10RollbackState.run (edits .preserveReads) before).2 (beginFrame before)
    ((j.original 1).bind (·.authorization), (j.original 2).isSome,
      j.fresh "old",j.fresh "parent",j.fresh "child",j.len) =
      (some 11,true,false,true,true,1) := by
  decide +kernel

theorem resultTags :
    returned 3 (some 0) = some true ∧ returned 3 (some 1) = some false ∧
    returned 3 (some 2) = none ∧ returned 3 none = none ∧
    returned 0 (some 0) = some false ∧ returned 0 none = some false := by
  decide +kernel

theorem publicationCases :
    outcome .contract (returned 3 (some 1)) true = .commit ∧
    outcome .contract (returned 3 (some 0)) true = .preserveReads ∧
    outcome .view (returned 3 (some 1)) true = .preserveReads ∧
    outcome .contract (returned 3 (some 2)) true = .rollbackAll ∧
    outcome .contract (returned 3 (some 1)) false = .rollbackAll ∧
    finished .commit true = true ∧ finished .preserveReads true = true ∧
    finished .commit false = false ∧ finished .preserveReads false = false ∧
    finished .rollbackAll true = false := by
  decide +kernel

private def earlier : Queue (Effect 2) :=
  [⟨stamp config.origin,.other 1⟩,⟨stamp config.origin,.register 7 "soraswap"⟩,
    ⟨stamp config.origin,.mint 7 0 10⟩].foldl (push change) empty

private def later := push change earlier ⟨stamp config.origin,.remove 7⟩
private def revert (how : Outcome) := finish how earlier.items.length later
private def policy (q : Queue (Effect 2)) := lookup change (fun _ => some .restricted) q 7

-- A rolled-back removal can leave the search bound at the end of the
-- prefix, one beyond the registration. Lookup must skip the mint.
theorem conservativeMarker :
    (earlier.mark,later.mark,(revert .preserveReads).mark,(revert .rollbackAll).mark) =
      (2,4,3,3) ∧
    policy earlier = some .global ∧ policy (revert .commit) = none ∧
    policy (revert .preserveReads) = some .global ∧
    policy (revert .rollbackAll) = some .global := by
  decide +kernel

theorem exactPrefix :
    (revert .preserveReads).items = earlier.items ∧
    (revert .rollbackAll).items = earlier.items ∧
    root false (revert .commit) = later ∧ root true (revert .commit) = empty := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def nestedBatch (tag : Nat) : Plan :=
  .issue register <| .call .contract tag
    (.issue mint <| .call .view 0 .done (.issue move .done))
    (.issue burn .done)

private def receipt (tag : Nat) :=
  run catalog fees queue .contract (nestedBatch tag) (List.replicate 4 config)

theorem successfulReplay :
    ((receipt 0).map fun (s,gas) =>
      (s.queued.mark,s.queued.items.length,policy s.queued,s.meter.used.items,
        s.meter.used.bytes,s.meter.refused,gas)) =
      some (1,4,some .global,4,288,false,[1,2,3,4]) := by
  rfl

theorem nestedOrder :
    ((receipt 0).map fun (s,_) => s.queued.items.map (·.instruction)) =
      some [.register 7 "soraswap",.mint 7 0 10,.move 7 0 1 4 .global,.burn 7 1 1] := by
  rfl

theorem finalReservationRefused :
    run catalog {fees with limit := ⟨4,287⟩} queue .contract (nestedBatch 0)
      (List.replicate 4 config) = none := by
  rfl

-- Receipt replay carries no runtime Result tag, even for a valid body.
theorem missingResultTag : (receipt 3).isSome = false := by
  decide +kernel

theorem invalidDispatch :
    run catalog fees queue .view (.call .contract 0 .done .done) [] = none ∧
    run catalog fees queue .contract (.call .initializer 0 .done .done) [] = none ∧
    run catalog fees queue .contract (.call .view 0 (.issue register .done) .done) [config] =
      none := by
  exact ⟨rfl,rfl,rfl⟩

theorem settingsMismatch :
    run catalog fees queue .contract (.call .contract 0 (.issue register .done) .done) [] =
      none ∧
    run catalog fees queue .contract (.call .view 0 .done .done) [config] = none := by
  exact ⟨rfl,rfl⟩

end SoraSwap.CodeC10RollbackChecks
