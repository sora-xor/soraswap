/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchPartition

/-! Compute account movements on the whole stream without choosing
between compatible groupings. Look up each event only after validating
that the stream has at least one partition into complete payments. -/
namespace SoraSwap.BranchBalances
open BranchPartition (Compatible)
open BranchTape (rows)
open PaymentPartition (possible possible_iff)
open SiteCandidates (Context)
open SiteReplay (History)
open RequestBook (Ticket)
open Ledger (Op Asset State)
open SourceStatement (finish project Statement Totals)

variable {n : Nat} {β : Type} [DecidableEq β] {emit : Op n → β}
    {e y : Context n} {ks other : List Ticket} {s t : State n} {hs : History n}
    {flat : List β} {ops : List (Op n)}

def accepted (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) :=
  decide ks.Nodup && possible (List.map emit) (rows e ks) flat

def lookup (emit : Op n → β) (candidates : List (Op n)) (event : β) :=
  candidates.find? fun op => decide (emit op = event)

def operations (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) :=
  if accepted emit e ks flat then flat.mapM (lookup emit (rows e ks).flatten.flatten) else none

def apply (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) (s : State n) :=
  (operations emit e ks flat).bind (SiteReplay.applyBatch s)

def statement (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β)
    (w : Fin n) (a : Asset) (opening : Nat) :=
  (operations emit e ks flat).bind fun items => finish opening (project w a items)

theorem accepted_iff :
    accepted emit e ks flat = true ↔ ∃ hs, Compatible emit e ks flat hs := by
  simp only [accepted,Bool.and_eq_true,decide_eq_true_eq,possible_iff,BranchPartition.asMatch]
  grind

omit [DecidableEq β] in
theorem included {rs : List (History n)} (fits : BranchIndex.Fits rs hs) :
    hs.flatten ⊆ rs.flatten.flatten := by
  induction rs generalizing hs with
  | nil => cases hs <;> simp_all [BranchIndex.Fits]
  | cons r rs ih =>
    cases hs with
    | nil => contradiction
    | cons x hs =>
      rw [BranchIndex.Fits] at fits
      simp only [List.flatten_cons,List.flatten_append]
      intro op hit
      exact List.mem_append.mpr ((List.mem_append.mp hit).imp
        (fun h => List.mem_flatten.mpr ⟨x,fits.1,h⟩) (fun h => ih fits.2 h))

theorem convert {candidates : List (Op n)} (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (sub : ops ⊆ candidates) : (ops.map emit).mapM (lookup emit candidates) = some ops := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have first : lookup emit candidates (emit op) = some op := by
      unfold lookup
      cases h : candidates.find? (fun x => decide (emit x = emit op)) with
      | none => exact False.elim ((List.find?_eq_none.mp h) op (sub List.mem_cons_self)
          (decide_eq_true rfl))
      | some x =>
        have hit := List.find?_some h
        exact congrArg some ((faithful x op).mp (of_decide_eq_true hit))
    have rest := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.mapM_cons,first,rest]
    rfl

theorem recovered (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (ok : Compatible emit e ks flat hs) :
    operations emit e ks flat = some hs.flatten := by
  rw [operations,ite_eq_left (accepted_iff.mpr ⟨_,ok⟩),← ok.2.2]
  exact convert faithful (included ok.2.1)

theorem operations_iff (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    operations emit e ks flat = some ops ↔
      ∃ hs, Compatible emit e ks flat hs ∧ hs.flatten = ops := by
  constructor
  · intro seen
    by_cases ok : accepted emit e ks flat = true
    · obtain ⟨hs,valid⟩ := accepted_iff.mp ok
      exact ⟨_,valid,Option.some.inj ((recovered faithful valid).symm.trans seen)⟩
    · simp [operations,ok] at seen
  · rintro ⟨_,valid,rfl⟩
    exact recovered faithful valid

theorem replay_iff (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    apply emit e ks flat s = some t ↔
      ∃ code hs, BranchPartition.replay emit e s ks flat code = some (hs,t) := by
  rw [apply,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨ops,seen,paid⟩
    obtain ⟨hs,ok,rfl⟩ := (operations_iff faithful).mp seen
    obtain ⟨code,read⟩ := BranchPartition.readable.mpr ok
    exact ⟨_,_,BranchPartition.replay_iff.mpr ⟨read,paid⟩⟩
  · rintro ⟨code,hs,seen⟩
    obtain ⟨read,paid⟩ := BranchPartition.replay_iff.mp seen
    exact ⟨_,recovered faithful (BranchPartition.readable.mp ⟨_,read⟩),paid⟩

theorem independent (counts : PathCounts.Checked e.entries e.table)
    (same : BranchReader.Same e y ks) (w : Fin n) (a : Asset) (opening : Nat) :
    operations emit e ks flat = operations emit y ks flat ∧
    apply emit e ks flat s = apply emit y ks flat s ∧
    statement emit e ks flat w a opening = statement emit y ks flat w a opening := by
  simp [apply,statement,operations,accepted,BranchReader.preserved counts same]

/-- Once each context passes, neither the tickets nor the candidate
sets have to agree for the same events to yield the same movements. -/
theorem ungrouped (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (one : accepted emit e ks flat = true) (two : accepted emit y other flat = true) :
    operations emit e ks flat = operations emit y other flat ∧
    (∀ s, apply emit e ks flat s = apply emit y other flat s) ∧
    ∀ w a opening, statement emit e ks flat w a opening = statement emit y other flat w a opening := by
  obtain ⟨_,left⟩ := accepted_iff.mp one
  obtain ⟨_,right⟩ := accepted_iff.mp two
  have eq : operations emit e ks flat = operations emit y other flat := by
    rw [recovered faithful left,recovered faithful right]
    exact congrArg some ((BranchPartition.word faithful _ _).mp (left.2.2.trans right.2.2.symm))
  simp [apply,statement,eq]

end SoraSwap.BranchBalances
