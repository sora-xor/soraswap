/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionLayout
import SoraSwap.EmissionIdentity

/-! The writer is private and fallible. Success requires equal row
counts, representable fields, supported alternatives and a successful
checked append at every step. No failed prefix is a result. -/
namespace SoraSwap.EmissionWriter
open StateRoot (Bytes)
open EmissionInput (Projection aligned supported project document)
open EmissionOps (valid blocks render)
open EmissionProgram (program)
open EmissionBuffer (run Fits)
open EmissionIdentity (Same)
open ExportRecord (Record write read)

abbrev Reserve := Nat → Nat → Bool

def emit (p : Projection) (limit : Nat) (reserve : Reserve) : Option Bytes :=
  if aligned p && valid (program p) then run limit reserve (blocks (program p))
  else none

def Space (p : Projection) (limit : Nat) (reserve : Reserve) :=
  ∀ pre block post, blocks (program p) = pre ++ block :: post →
    Fits limit reserve pre.flatten.length block.length

variable {p q : Projection} {limit budget : Nat} {reserve other : Reserve}
  {b c : Bytes} {r : Record}

theorem success : emit p limit reserve = some b ↔
    aligned p = true ∧ valid (program p) = true ∧ Space p limit reserve ∧
      b = write (document p) := by
  unfold emit
  split
  · rename_i h
    obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp h
    have bytes := EmissionLayout.exact v
    unfold render at bytes
    constructor
    · intro ran
      have eq := (EmissionBuffer.sound ran).1
      subst b
      exact ⟨a,v,EmissionBuffer.accepted.mp ran,bytes⟩
    · rintro ⟨_,_,sp,eq⟩
      rw [eq,← bytes]
      exact EmissionBuffer.accepted.mpr sp
  · rename_i bad
    exact ⟨by intro h; contradiction,fun h => False.elim
      (bad (Bool.and_eq_true_iff.mpr ⟨h.1,h.2.1⟩))⟩

theorem rejected : emit p limit reserve = none ↔
    aligned p = false ∨ valid (program p) = false ∨ ¬ Space p limit reserve := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  simp only [success]
  cases aligned p <;> cases valid (program p) <;> simp

theorem transport (ok : emit p limit reserve = some b) :
    project p = some (document p) ∧ read b = some (document p) ∧ b.length ≤ limit := by
  obtain ⟨a,v,sp,eq⟩ := success.mp ok
  refine ⟨EmissionIdentity.success.mpr ⟨a,EmissionLayout.variants v,rfl⟩,
    ExportRecord.exact.mpr eq.symm,?_⟩
  rw [eq,← EmissionLayout.exact v]
  exact (EmissionBuffer.sound (EmissionBuffer.accepted.mpr sp)).2

theorem exact (width : limit < 2^64)
    (mem : ∀ n m, n + m ≤ limit → reserve n m = true) :
    emit p limit reserve = some b ↔ aligned p = true ∧ valid (program p) = true ∧
      b = write (document p) ∧ b.length ≤ limit := by
  constructor
  · intro ok
    obtain ⟨a,v,_,eq⟩ := success.mp ok
    exact ⟨a,v,eq,(transport ok).2.2⟩
  · rintro ⟨a,v,eq,bound⟩
    refine success.mpr ⟨a,v,EmissionBuffer.accepted.mp
      ((EmissionBuffer.exact _ _ _ width mem).mpr ?_),eq⟩
    rw [eq,← EmissionLayout.exact v] at bound
    exact bound

theorem budgetExceeded (large : limit < (write (document p)).length) :
    emit p limit reserve = none := by
  cases h : emit p limit reserve with
  | none => rfl
  | some out =>
    have bound := (transport h).2.2
    rw [(success.mp h).2.2.2] at bound
    exact (Nat.not_le_of_gt large bound).elim

theorem unsupported (bad : supported p = false) : emit p limit reserve = none := by
  apply rejected.mpr
  cases v : valid (program p) with
  | false => exact .inr (.inl rfl)
  | true => rw [EmissionLayout.variants v] at bad; contradiction

theorem acceptedRecord (ok : emit p limit reserve = some b) :
    read b = some r ↔ r = document p := by
  rw [(transport ok).2.1,Option.some.injEq,eq_comm]

theorem identical (ok : emit p limit reserve = some b) (also : emit q budget other = some c) :
    b = c ↔ Same p q := by
  obtain ⟨_,v,_,eq⟩ := success.mp ok
  obtain ⟨_,u,_,eq'⟩ := success.mp also
  rw [eq,eq']
  exact EmissionIdentity.wire (EmissionLayout.variants v) (EmissionLayout.variants u)

theorem same_program (h : Same p q) : program p = program q := by
  unfold program
  simp only [EmissionPages.chunks]
  rw [h.pin,h.parent,h.result,h.deliveries,h.events,
    h.openingAssets,h.closingAssets,h.openingDefinitions,h.closingDefinitions,
    h.openingIncarnations,h.closingIncarnations,h.executionHeader,h.entries,h.checked]

theorem repaginated (h : Same p q) : emit p limit reserve = emit q limit reserve := by
  have eq : aligned p = aligned q := by rw [aligned,aligned,h.checked,h.entries,h.deliveries]
  rw [emit,emit,eq,same_program h]

theorem deterministic (ok : emit p limit reserve = some b) (also : emit p budget other = some c) :
    b = c :=
  (success.mp ok).2.2.2.trans (success.mp also).2.2.2.symm

end SoraSwap.EmissionWriter
