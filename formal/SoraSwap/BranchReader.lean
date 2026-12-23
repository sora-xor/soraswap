/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchArchive
import SoraSwap.BranchOrder

/-!
Read one private branch choice only where necessary. The per-wallet
fold uses a restricted credential directory and request-specific reads.
The tape can identify all amounts to anyone with the candidate rows,
so it must be protected just like the original payment history.
-/
namespace SoraSwap.BranchReader
open BranchArchive (width report)
open BranchTape (row rows read replay pack)
open BranchScope (Shared Retained)
open BranchPrivacy (restrict)
open BranchIndex (decode select)
open SiteCandidates (Context)
open SourceStatement (Totals project finish)
open SourceScope (Defaults)
open Ledger (Asset Op State)
open RequestBook (Ticket)

variable {n : Nat} {e y : Context n} {ks : List Ticket} {tape other : List Nat}
  {hs more : SiteReplay.History n}

def Same (e y : Context n) (ks : List Ticket) :=
  Shared e y ∧ ∀ k ∈ ks, Retained e y k

theorem preserved (counts : PathCounts.Checked e.entries e.table) (same : Same e y ks) :
    rows e ks = rows y ks := by
  apply List.map_inj_left.mpr
  intro k hit
  unfold row
  rw [BranchOrder.same counts same.1 (same.2 k hit)]

theorem stable (counts : PathCounts.Checked e.entries e.table) (same : Same e y ks)
    (s : State n) (tape : List Nat) :
    width e ks = width y ks ∧ read e ks tape = read y ks tape ∧
      replay e s ks tape = replay y s ks tape ∧
      ∀ (β : Type) [DecidableEq β] (see : List (Op n) → β) values,
        pack see e ks values = pack see y ks values := by
  simp [width,replay,BranchTape.read,pack,preserved counts same]

theorem disclosure (counts : PathCounts.Checked e.entries e.table) (same : Same e y ks)
    (left : read e ks tape = some hs) (right : read y ks other = some more) :
    tape = other ↔ hs = more := by
  have eq : read e ks other = read y ks other := by rw [BranchTape.read,BranchTape.read,preserved counts same]
  rw [← eq] at right
  exact ⟨fun h => Option.some.inj ((h ▸ left).symm.trans right),
    fun h => BranchTape.canonical (h ▸ left) right⟩

def fold (e : Context n) (f : Ticket → Defaults n) (w : Fin n) (a : Asset) :
    List Ticket → List Nat → Option Totals
  | [],code => if code = [] then some ⟨0,0⟩ else none
  | k :: rest,code => do
    let (ops,tail) ← select (row (restrict e k (f k)) k) code
    let current := project w a ops
    let later ← fold e f w a rest tail
    return ⟨current.paid + later.paid,current.received + later.received⟩

def statement (e : Context n) (f : Ticket → Defaults n) (w : Fin n) (a : Asset)
    (opening : Nat) (ks : List Ticket) (code : List Nat) :=
  if ks.Nodup then (fold e f w a ks code).bind (finish opening) else none

theorem aggregate (counts : PathCounts.Checked e.entries e.table)
    (f : Ticket → Defaults n) (w : Fin n) (a : Asset) (ks : List Ticket) (code : List Nat) :
    fold e f w a ks code = (decode (rows e ks) code).map (fun xs => project w a xs.flatten) := by
  induction ks generalizing code with
  | nil => cases code <;> rfl
  | cons k ks ih =>
    have restricted : row (restrict e k (f k)) k = row e k := by
      unfold row
      rw [← BranchOrder.ordered counts]
    rw [fold,restricted,show rows e (k :: ks) = row e k :: rows e ks from rfl,decode]
    cases select (row e k) code with
    | none => rfl
    | some pair =>
      obtain ⟨ops,tail⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,ih]
      cases decode (rows e ks) tail <;> simp [project,Accounting.sumFor]

theorem equivalent (counts : PathCounts.Checked e.entries e.table) (f : Ticket → Defaults n)
    (w : Fin n) (a : Asset) (opening : Nat) (ks : List Ticket) (code : List Nat) :
    statement e f w a opening ks code = report e w a opening ks code := by
  rw [statement,aggregate counts,report,BranchTape.read]
  split
  · cases decode (rows e ks) code <;> rfl
  rfl

theorem privateReport (counts : PathCounts.Checked e.entries e.table) (same : Same e y ks)
    (f g : Ticket → Defaults n) (w : Fin n) (a : Asset) (opening : Nat) (code : List Nat) :
    statement e f w a opening ks code = statement y g w a opening ks code := by
  have cy : PathCounts.Checked y.entries y.table := by
    rw [← same.1.2.1,← same.1.2.2.1]
    exact counts
  rw [equivalent counts,equivalent cy,report,report,BranchTape.read,BranchTape.read,preserved counts same]

end SoraSwap.BranchReader
