/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.OptionsMark
import SoraSwap.OptionsZeroExamples

/-! Synthetic publication on a purchased shout position. -/
namespace SoraSwap.OptionsMarkExamples

open OptionsMark (Mark update context)
open OptionsPostedExamples (base funded bought start round)
open OptionsZeroExamples (feed manager exercise policy closed)
open OptionsCustody.Projection (put)
open PostedHistory (batch)

def first : Mark 1 := ⟨0,10_000,3,1,3⟩
def lower : Mark 1 := ⟨0,9_000,4,2,4⟩

/-- Updating the actual purchased book installs the same oracle evidence
    used by the zero-payment fixture, with the caller's clock preserved. -/
theorem install (now : AssetIntent.Ticket → Nat) :
    update {base with now := now} bought first = some {manager with now := now} := by
  have only : put base.feed first.key (some feed) = manager.feed := by
    funext k
    have zero : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  change some {base with now := now, opening := 3, feed := put base.feed first.key (some feed)} = _
  rw [only]
  rfl

theorem zero :
    update {base with now := manager.now} bought first = some manager ∧
    {bought with slot := first.now} = start ∧
    OptionsEmpty.step policy manager start (batch exercise) = some closed := by
  exact ⟨install manager.now,rfl,OptionsZeroExamples.settlement.1⟩

theorem extension :
    ∃ next, update manager start lower = some next ∧ ∃ f, next.feed 0 = some f ∧
      f.log = (context manager lower,lower.packet) :: feed.log ∧
      f.row.last = some lower.packet ∧ f.row.floor = 10_000 ∧
      update next {start with slot := lower.now} lower = none := by
  have someFeed : (update manager start lower).isSome = true := rfl
  obtain ⟨next,ok⟩ := Option.isSome_iff_exists.mp someFeed
  obtain ⟨_,g,h,_,_,log,_,last,floor,_⟩ :=
    OptionsMark.extended ok (show manager.feed lower.key = some feed from rfl)
  exact ⟨next,ok,g,h.feed,log,last,floor,OptionsMark.no_replay ok rfl (Int.le_refl _)⟩

theorem invalid :
    update base funded first = none ∧
    update base bought {first with level := -1} = none ∧
    update base bought {first with hash := 0} = none ∧
    update base bought {first with slot := 4} = none ∧
    update base bought {first with now := 6} = none ∧
    update base bought {first with now := 10,slot := 10} = none ∧
    update base bought {first with now := 1,slot := 1} = none ∧
    update manager bought lower = none ∧
    update manager {start with rounds := fun _ => {round with previous := 0}} lower = none ∧
    update manager closed lower = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.OptionsMarkExamples
