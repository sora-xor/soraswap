/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PaymentRanks
import SoraSwap.BranchReader

/-! Read committed requests against an ungrouped stream of principal
events. Reject duplicates. In the absence of private choices, a reader
of per-request movements must establish unique attribution. -/
namespace SoraSwap.BranchPartition
open Ledger (Op State Asset)
open BranchTape (rows)
open SiteCandidates (Context)
open SiteReplay (History)
open RequestBook (Ticket)
open SourceStatement (finish project)
open PaymentPartition (Match)
open BranchReader (Same preserved)

variable {n : Nat} {β : Type} [DecidableEq β] {emit : Op n → β}
    {e y : Context n} {ks : List Ticket} {s t : State n} {hs xs : History n}
    {flat : List β} {groups : List (List β)} {code other : List Nat}

def read (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) (code : List Nat) :=
  if ks.Nodup then PaymentRanks.read (List.map emit) (rows e ks) flat code else none

def extract (emit : Op n → β) (e : Context n) (ks : List Ticket)
    (flat : List β) (groups : List (List β)) :=
  if ks.Nodup then PaymentRanks.pack (List.map emit) (rows e ks) flat groups else none

def replay (emit : Op n → β) (e : Context n) (s : State n) (ks : List Ticket)
    (flat : List β) (code : List Nat) : Option (History n × State n) := do
  let batches ← read emit e ks flat code
  return (batches,← SiteReplay.applyBatch s batches.flatten)

def Compatible (emit : Op n → β) (e : Context n) (ks : List Ticket) (flat : List β) (hs : History n) :=
  ks.Nodup ∧ BranchIndex.Fits (rows e ks) hs ∧ hs.flatten.map emit = flat

omit [DecidableEq β] in
theorem asMatch :
    Compatible emit e ks flat hs ↔ ks.Nodup ∧ Match (List.map emit) (rows e ks) flat hs := by
  simp [Compatible,Match,List.flatMap_def]

theorem readable : (∃ code, read emit e ks flat code = some hs) ↔ Compatible emit e ks flat hs := by
  rw [asMatch]
  by_cases once : ks.Nodup <;> simp [read,once,PaymentRanks.fits]

theorem unique :
    read emit e ks flat [] = some hs ↔
      Compatible emit e ks flat hs ∧ ∀ xs, Compatible emit e ks flat xs → xs = hs := by
  by_cases once : ks.Nodup
  · simp only [read,once,ite_true,PaymentRanks.forced (BranchTape.distinct e ks),asMatch,true_and]
  · simp [read,once,Compatible]

omit [DecidableEq β] in
theorem original : Compatible emit e ks flat hs ↔
    (∃ tape, BranchTape.read e ks tape = some hs) ∧ hs.flatten.map emit = flat := by
  simp only [Compatible,BranchTape.checked]
  rw [← BranchIndex.possible]
  grind

theorem replay_iff : replay emit e s ks flat code = some (hs,t) ↔
    read emit e ks flat code = some hs ∧ SiteReplay.applyBatch s hs.flatten = some t := by
  simp [replay,Option.bind_eq_some_iff]

theorem range :
    (∃ code t, replay emit e s ks flat code = some (hs,t)) ↔
      hs ∈ SiteReplay.histories e s ks ∧ hs.flatten.map emit = flat := by
  rw [← BranchTape.range]
  constructor
  · rintro ⟨code,t,ok⟩
    obtain ⟨seen,paid⟩ := replay_iff.mp ok
    obtain ⟨⟨tape,hit⟩,eq⟩ := original.mp (readable.mp ⟨code,seen⟩)
    exact ⟨⟨_,_,BranchTape.replay_iff.mpr ⟨hit,paid⟩⟩,eq⟩
  · rintro ⟨⟨tape,t,ok⟩,eq⟩
    obtain ⟨hit,paid⟩ := BranchTape.replay_iff.mp ok
    obtain ⟨code,seen⟩ := readable.mpr (original.mpr ⟨⟨_,hit⟩,eq⟩)
    exact ⟨code,t,replay_iff.mpr ⟨seen,paid⟩⟩

omit [DecidableEq β] in
theorem word (faithful : ∀ x y, emit x = emit y ↔ x = y) (xs ys : List (Op n)) :
    xs.map emit = ys.map emit ↔ xs = ys :=
  List.map_inj_right fun a b => (faithful a b).mp

theorem packed (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    extract emit e ks flat groups = some code ↔
      ∃ hs, read emit e ks flat code = some hs ∧ hs.map (List.map emit) = groups := by
  by_cases once : ks.Nodup <;>
    simp [read,extract,once,PaymentRanks.packed (word faithful) (BranchTape.distinct e ks)]

theorem inverse (faithful : ∀ x y, emit x = emit y ↔ x = y) :
    extract emit e ks flat (hs.map (List.map emit)) = some code ↔ read emit e ks flat code = some hs := by
  by_cases once : ks.Nodup <;>
    simp [read,extract,once,PaymentRanks.inverse (word faithful) (BranchTape.distinct e ks)]

theorem bound (ok : read emit e ks flat code = some hs) :
    code.length ≤ BranchArchive.width e ks := by
  unfold read at ok
  split at ok
  · exact PaymentRanks.bound ok
  · contradiction

theorem disclosure (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (left : read emit e ks flat code = some hs) (right : read emit e ks flat other = some xs) :
    code = other ↔ hs = xs := by
  constructor
  · rintro rfl; exact Option.some.inj (left.symm.trans right)
  · rintro rfl
    exact Option.some.inj (((inverse faithful).mpr left).symm.trans ((inverse faithful).mpr right))

theorem independent (counts : PathCounts.Checked e.entries e.table) (same : Same e y ks) :
    read emit e ks flat code = read emit y ks flat code ∧
    extract emit e ks flat groups = extract emit y ks flat groups ∧
    replay emit e s ks flat code = replay emit y s ks flat code := by
  simp [read,extract,replay,preserved counts same]

omit [DecidableEq β] in
theorem movements (faithful : ∀ x y, emit x = emit y ↔ x = y)
    (one : Compatible emit e ks flat hs) (two : Compatible emit y ks flat xs) :
    hs.flatten = xs.flatten :=
  (word faithful _ _).mp (one.2.2.trans two.2.2.symm)

end SoraSwap.BranchPartition
