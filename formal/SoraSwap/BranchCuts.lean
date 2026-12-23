/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchBalances
import SoraSwap.PaymentBoundaries
import SoraSwap.SiteStatement

/-! Some wallets have the same totals across every permitted boundary.
Require agreement on precisely the requested projection. The computation
needs neither grouped events nor a rank for any request. -/
namespace SoraSwap.BranchCuts
open Ledger (Op Asset State)
open SiteCandidates (Context)
open SiteReplay (History)
open BranchPartition (Compatible asMatch)
open BranchBalances (operations recovered operations_iff)
open SourceStatement (Totals Statement project finish)
open RequestBook (Ticket)
open BranchTape (rows)

variable {n : Nat} {β γ : Type} [DecidableEq β] {emit : Op n → β}
    {e y : Context n} {ks : List Ticket} {flat : List β} {hs : History n} {i j : Nat}
    {w : Fin n} {a : Asset} {opening : Nat} {out : Statement}

def offsets (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) (i : Nat) :=
  if ks.Nodup then PaymentBoundaries.offsets (List.map emit) (rows e ks) flat i else []

theorem member : j ∈ offsets emit e ks flat i ↔ i ≤ ks.length ∧
    ∃ hs, Compatible emit e ks flat hs ∧ (hs.take i).flatten.length = j := by
  by_cases once : ks.Nodup
  · simp [offsets,once,PaymentBoundaries.mem_iff,asMatch,rows,PaymentCuts.offset,
      List.flatMap_def,Function.comp_def]
  · simp [offsets,once,Compatible]

theorem forced : offsets emit e ks flat i = [j] ↔ i ≤ ks.length ∧
    (∃ hs, Compatible emit e ks flat hs) ∧
    ∀ hs, Compatible emit e ks flat hs → (hs.take i).flatten.length = j := by
  by_cases once : ks.Nodup
  · simp [offsets,once,PaymentBoundaries.forced_iff,asMatch,rows,PaymentCuts.offset,
      List.flatMap_def,Function.comp_def]
  · simp [offsets,once,Compatible]

theorem conflict (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    (∃ hs xs, Compatible emit e ks flat hs ∧ Compatible emit e ks flat xs ∧ hs ≠ xs) ↔
      ∃ i, 0 < i ∧ i < ks.length ∧ ∃ j ∈ offsets emit e ks flat i,
        ∃ k ∈ offsets emit e ks flat i, j ≠ k := by
  by_cases once : ks.Nodup
  · have h := (PaymentPartition.ambiguous_iff (render := List.map emit) (flat := flat)
      (rows := rows e ks)).symm.trans (PaymentBoundaries.ambiguous_iff (BranchPartition.word faithful))
    simpa [offsets,once,asMatch,rows] using h
  · simp [offsets,once,Compatible]

def consensus [DecidableEq γ] (emit : Op n → β) (e : Context n) (ks : List Ticket)
    (flat : List β) (i : Nat) (measure : List (Op n) → γ) : Option γ := do
  let all ← operations emit e ks flat
  SiteAgreement.single (((offsets emit e ks flat i).map fun j => measure (all.take j)).eraseDups)

theorem take (hs : History n) (i : Nat) :
    hs.flatten.take (hs.take i).flatten.length = (hs.take i).flatten := by
  have eq : hs.flatten = (hs.take i).flatten ++ (hs.drop i).flatten := by
    rw [← List.flatten_append,List.take_append_drop]
  rw [eq,List.take_left]

theorem exact [DecidableEq γ] {measure : List (Op n) → γ} {value : γ}
    (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    consensus emit e ks flat i measure = some value ↔
      i ≤ ks.length ∧ (∃ hs, Compatible emit e ks flat hs) ∧
      ∀ hs, Compatible emit e ks flat hs → measure (hs.take i).flatten = value := by
  simp only [consensus,Option.bind_eq_bind,Option.bind_eq_some_iff,
    SiteAgreement.single_iff (SiteMachine.nodup _),List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨ops,seen,⟨j,mem,_⟩,same⟩
    obtain ⟨le,hs,h,_⟩ := member.mp mem
    refine ⟨le,⟨_,h⟩,?_⟩
    intro xs ok
    have eq := Option.some.inj (seen.symm.trans (recovered faithful ok))
    exact same _ ⟨_,member.mpr ⟨le,xs,ok,rfl⟩,by rw [eq,take]⟩
  · rintro ⟨le,⟨hs,h⟩,all⟩
    have seen := recovered faithful h
    refine ⟨_,seen,⟨_,member.mpr ⟨le,hs,h,rfl⟩,by rw [take,all hs h]⟩,?_⟩
    rintro _ ⟨j,mem,rfl⟩
    obtain ⟨_,xs,ok,rfl⟩ := member.mp mem
    rw [Option.some.inj (seen.symm.trans (recovered faithful ok)),take,all xs ok]

def statement (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β)
    (i : Nat) (w : Fin n) (a : Asset) (opening : Nat) :=
  (consensus emit e ks flat i (project w a)).bind (finish opening)

theorem statement_iff (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (valid : Compatible emit e ks flat hs) (le : i ≤ ks.length) :
    statement emit e ks flat i w a opening = some out ↔
      (∀ xs, Compatible emit e ks flat xs →
        project w a (xs.take i).flatten = project w a (hs.take i).flatten) ∧
      finish opening (project w a (hs.take i).flatten) = some out := by
  rw [statement,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨amount,ok,paid⟩
    have all := ((exact faithful).mp ok).2.2
    rw [all hs valid]
    exact ⟨all,paid⟩
  · rintro ⟨all,paid⟩
    exact ⟨_,(exact faithful).mpr ⟨le,⟨_,valid⟩,all⟩,paid⟩

theorem independent (counts : PathCounts.Checked e.entries e.table) (same : BranchReader.Same e y ks) :
    offsets emit e ks flat i = offsets emit y ks flat i ∧
    statement emit e ks flat i w a opening = statement emit y ks flat i w a opening := by
  simp [statement,consensus,offsets,operations,BranchBalances.accepted,BranchReader.preserved counts same]

end SoraSwap.BranchCuts
