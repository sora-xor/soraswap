/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillEntry
import SoraSwap.FillCredit

/-!
Join the caller stack projections. FillPosting uses offsets relative
to the caller. FillPayments reserves 80 bytes below the caller and
FillCredit reserves 176. Keep all stores, including shadowed spills.
-/
namespace SoraSwap.FillFrame
open FillPosting (block entry cursorInit cursorSave)
open FillPayments (Cell)

def written (pc : Nat) (code : List Nat) : Option FillPosting.Locations := do
  let begin := {entry with pc := pc, regs := (21,.field .active) :: entry.regs}
  let s ← code.foldlM FillPosting.step begin
  return s.frame

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem stores :
    written 6806 cursorInit = some [(64,.field .active),(40,.field .direction)] ∧
    written 6824 block = some
      [(176,.field .direction),(168,.field .fee),(160,.field .key),
       (152,.field .quote),(152,.field .key),(152,.field .base),(152,.field .key),
       (40,.field .direction)] ∧
    written 6869 cursorSave = some [(64,.field .key),(40,.field .direction)] := by
  decide

theorem fee_tables :
    FillCredit.initial.regs 10 = .addr (176+160) ∧
    FillCredit.initial.regs 12 = .addr (176+192) ∧
    FillCredit.initial.memory (176+160) = .key ∧
    FillCredit.initial.memory (176+168) = .fee ∧
    FillCredit.initial.memory (176+176) = .direction := by decide

/-- Memory coordinate relative to the payment interpreter. Expose the
    persistent slots and mask the link padding and uninitialized region.
    A cursor label denotes the current value of FillBuffer.cursor. -/
abbrev Memory := Nat → Cell

def expose (m : Memory) : Memory := fun i =>
  if 80 ≤ i ∧ i < 232 ∧ i % 8 = 0 ∧ i ≠ 88 then m i else .missing

def beginMemory : Option Memory := do
  let state ← FillEntry.directionCode.foldlM
    (fun s w => FillEntry.step s w FillEntry.directionArgs false false)
    ⟨FillEntry.start 6758,none⟩
  return state.vm.memory

def cursor (m : Memory) : Memory := FillPayments.replace m (80+64) (.data .cursor)

def ready (m : Memory) : Prop :=
  ∀ i ∈ List.range 19, expose m (80+8*i) = FillPayments.initial.memory (80+8*i)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem begin_slots : (beginMemory.map fun m => (List.range 19).map
    (fun i => expose (cursor m) (80+8*i))) =
    some ((List.range 19).map fun i => FillPayments.initial.memory (80+8*i)) := by
  decide

theorem initialized {m : Memory} (start : beginMemory = some m) : ready (cursor m) := by
  have eq := begin_slots
  rw [start,Option.map_some] at eq
  exact List.map_inj_left.mp (Option.some.inj eq)

def iteration (m scratch : Memory) : Memory :=
  cursor (fun i => if [80+152,80+160,80+168,80+176,80+192].contains i then scratch i else m i)

/-- Allow different arbitrary values at every scratch write on every
    iteration. Neither a spill nor the fee result may alter a live input. -/
theorem stable {m : Memory} (agree : ready m) (scratch : Memory) : ready (iteration m scratch) := by
  intro i mem
  have bound := List.mem_range.mp mem
  have prior := agree i mem
  by_cases here : 80+8*i = 144
  · rw [here]
    rfl
  · have small : 80+8*i < 232 := by omega
    have other : [80+152,80+160,80+168,80+176,80+192].contains (80+8*i) = false := by
      simp
      omega
    simpa only [expose,iteration,cursor,FillPayments.replace,here,ite_false,other,
      Bool.false_eq_true] using prior

theorem loop {m : Memory} (start : beginMemory = some m) (scratch : List Memory) :
    ready (scratch.foldl iteration (cursor m)) := by
  have aux (s : Memory) (h : ready s) (ss : List Memory) : ready (ss.foldl iteration s) := by
    induction ss generalizing s with
    | nil => exact h
    | cons x xs ih => exact ih _ (stable h x)
  exact aux _ (initialized start) _

/-- A successful prologue actually reaches the required interface. No
    extra postulated stack contents are needed to start the induction. -/
theorem slots (scratch : List Memory) :
    ∃ m, beginMemory = some m ∧ ready (scratch.foldl iteration (cursor m)) := by
  cases start : beginMemory with
  | none =>
    have h := begin_slots
    rw [start] at h
    contradiction
  | some m => exact ⟨m,rfl,loop start scratch⟩

/-- Compare the full masked memory functions. Only the live slots are
    exposed in the payment projection. -/
theorem payments {m : Memory} (ok : ready m) : expose m = FillPayments.initial.memory := by
  funext i
  by_cases live : 80 ≤ i ∧ i < 232 ∧ i % 8 = 0
  · have h := ok ((i-80)/8) (List.mem_range.mpr (by omega))
    rwa [show 80+8*((i-80)/8) = i by omega] at h
  · have unknown : expose m i = .missing := by
      unfold expose
      exact ite_eq_right (by omega)
    rw [unknown]
    change Cell.missing = FillPayments.initial.memory i
    unfold FillPayments.initial
    dsimp only
    split <;> first | rfl | omega

/-- Start the tail on the actual persistent words from this prologue,
    after arbitrary spills and fee results at the recorded displacements. -/
theorem tail (scratch : List Memory) (c : FillPayments.Conditions) :
    ∃ m, beginMemory = some m ∧
      FillPayments.run c FillPayments.program
        {FillPayments.initial with memory := expose (scratch.foldl iteration (cursor m))} 256 =
          some (FillPayments.expected c) := by
  obtain ⟨m,start,agree⟩ := slots scratch
  refine ⟨m,start,?_⟩
  rw [payments agree]
  exact FillPayments.trace c

end SoraSwap.FillFrame
