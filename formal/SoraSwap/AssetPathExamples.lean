/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathBound

/-!
Small synthetic programs exercise the recognizer. A successful word
witnesses structural control flow only. Conditions and amounts are
abstract, and these examples make no assumptions about a deployed bundle.
-/
namespace SoraSwap.AssetPathExamples

open AssetAccess (Op)
open AssetPath (Code Site Runs accepts accepts_iff exact_sites)

def sale : Code :=
  .seq (.write 0 .register) (.seq (.write 1 .mint)
    (.choice (.call "surplus" (.write 0 .transfer)) .skip))

theorem order :
    accepts Site.kind "sale" sale [.register,.mint] = true ∧
    accepts Site.kind "sale" sale [.register,.mint,.transfer] = true ∧
    accepts Site.kind "sale" sale [.mint,.register] = false ∧
    accepts Site.kind "sale" sale [.register,.transfer,.mint] = false ∧
    accepts Site.kind "sale" sale [.register,.mint,.mint] = false := by
  decide +kernel

/-- Both branches consume one transfer. Only the continuing branch
    reaches the burn. Deduplicating by suffix alone would lose an exit. -/
def choose : Code :=
  .seq (.choice (.seq (.write 0 .transfer) .ret) (.write 1 .transfer)) (.write 2 .burn)

theorem exits :
    accepts Site.kind "send" choose [.transfer] = true ∧
    accepts Site.kind "send" choose [.transfer,.burn] = true ∧
    accepts Site.kind "send" choose [.transfer,.transfer,.burn] = false ∧
    accepts id "send" choose [⟨["send"],0,.transfer⟩,⟨["send"],2,.burn⟩] = false ∧
    accepts id "send" choose [⟨["send"],1,.transfer⟩,⟨["send"],2,.burn⟩] = true := by
  decide +kernel

/-- Each iteration calls the same nested writer. A return in the
    callee skips its remaining writes but resumes the caller. -/
def route : Code :=
  .seq (.loop 2 (.call "pool" (.call "pay"
    (.seq (.write 0 .transfer) (.seq .ret (.write 1 .burn)))))) (.write 0 .transfer)

def paid : Site := ⟨["pay","pool","route"],0,.transfer⟩
def settled : Site := ⟨["route"],0,.transfer⟩

theorem occurrences :
    Runs "route" route [paid,paid,settled] ∧
    ¬ Runs "route" route [paid,settled] ∧
    ¬ Runs "route" route [paid,settled,paid] ∧
    ¬ Runs "route" route [paid,{paid with ordinal := 1},settled] ∧
    ¬ Runs "route" route [paid,{paid with stack := ["pay","route"]},settled] ∧
    accepts Site.kind "route" route ([paid,settled,paid].map Site.kind) = true := by
  simp only [← exact_sites]
  decide +kernel

/-- A collection supplies any number of complete pairs up to its
    capacity. Each pair visits two distinct transfer sites. -/
def scan : Code := .upto 2 (.call "split" (.seq (.write 0 .transfer) (.write 1 .transfer)))

theorem collection :
    accepts Site.kind "scan" scan [] = true ∧
    accepts Site.kind "scan" scan [.transfer,.transfer] = true ∧
    accepts Site.kind "scan" scan (List.replicate 4 .transfer) = true ∧
    accepts Site.kind "scan" scan (List.replicate 3 .transfer) = false ∧
    accepts Site.kind "scan" scan (List.replicate 6 .transfer) = false ∧
    accepts Site.kind "fixed" (.loop 2 (.write 0 .transfer)) [.transfer] = false := by
  decide +kernel

theorem scan_limit {ops : List Op} (ok : accepts Site.kind "scan" scan ops = true) :
    ops.length ≤ 4 ∧ ops.count .transfer ≤ 4 ∧ ops.count .mint = 0 := by
  obtain ⟨word,run,rfl⟩ := (accepts_iff ..).mp ok
  rw [List.length_map]
  exact ⟨run.length,run.count .transfer,Nat.eq_zero_of_le_zero (run.count .mint)⟩

/-- A break affects only the inner loop. A return reaches the function
    boundary even through an enclosing loop. -/
def rounds (exit : Code) : Code :=
  .seq (.loop 2 (.seq (.loop 3 (.seq (.write 0 .transfer) exit)) (.write 1 .burn)))
    (.write 2 .mint)

theorem loop_exits :
    accepts Site.kind "tick" (rounds .brk) [.transfer,.burn,.transfer,.burn,.mint] = true ∧
    accepts Site.kind "tick" (rounds .brk) [.transfer,.burn,.mint] = false ∧
    accepts Site.kind "tick" (rounds .ret) [.transfer] = true ∧
    accepts Site.kind "tick" (rounds .ret) [.transfer,.mint] = false ∧
    accepts Site.kind "tick" (.loop 1 (.call "bad" .brk)) [] = false := by
  decide +kernel

/-- A rejected attempted payment does not contribute a successful
    prefix. A literal zero-iteration loop never enters its body. -/
theorem refusal :
    accepts Site.kind "guard" (.seq (.write 0 .transfer) .reject) [.transfer] = false ∧
    accepts Site.kind "guard" (.seq (.write 0 .transfer) .reject) [] = false ∧
    accepts Site.kind "guard" (.choice .reject (.write 0 .burn)) [.burn] = true ∧
    accepts Site.kind "guard" (.choice .reject (.write 0 .burn)) [] = false ∧
    accepts Site.kind "guard" (.loop 0 .reject) [] = true ∧
    accepts Site.kind "guard" (.loop 1 .reject) [] = false ∧
    accepts Site.kind "guard" (.upto 1 .reject) [] = true := by
  decide +kernel

end SoraSwap.AssetPathExamples
