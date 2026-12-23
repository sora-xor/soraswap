/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchIndex

/-!
Encode just the positions that admit at least two nonempty predictions.
A successful decoding is a possible source history with a single
consistent site assignment. The selection itself must stay private.
-/
namespace SoraSwap.BranchTape
open SiteCandidates (Context candidates forget)
open SiteReplay (History possible)
open RequestBook (Ticket)
open Ledger (Op State)
open BranchIndex (Rows Fits encode decode cost)
open BranchDirect (Ready direct)
open SourceBatch (Inputs)
open SourceReplay (requests Rebuilt)
open SiteJournal (payments)
open MultiSigner (Step ledger)
open SignerTimeline (Population)

variable {n : Nat} {e : Context n} {ks : List Ticket} {s t : State n}
  {hs : History n} {tape : List Nat} {key : Ticket} {ops : List (Op n)}
  {p : Population} {xs : List (Step p n)} {env : Inputs n}

def row (e : Context n) (k : Ticket) :=
  (candidates e k.1 k.2).filter fun xs => !xs.isEmpty

def rows (e : Context n) (ks : List Ticket) := ks.map (row e)

theorem distinct (e : Context n) (ks : List Ticket) : Rows (rows e ks) := by
  intro r hit
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
  exact (SiteCandidates.distinct ..).sublist List.filter_sublist

theorem fits :
    Fits (rows e ks) hs ↔ SiteReplay.Fits (possible e) ks hs := by
  induction ks generalizing hs with
  | nil => cases hs <;> simp [rows,Fits,SiteReplay.Fits]
  | cons k ks ih =>
    cases hs with
    | nil => simp [rows,Fits,SiteReplay.Fits]
    | cons x xs =>
      change Fits (row e k :: rows e ks) (x :: xs) ↔ _
      rw [Fits,ih,SiteReplay.Fits]
      simp [row,possible,and_comm,and_assoc]

def pack {β : Type} [DecidableEq β] (see : List (Op n) → β)
    (e : Context n) (ks : List Ticket) (values : List β) :=
  if ks.Nodup then encode see (rows e ks) values else none

def read (e : Context n) (ks : List Ticket) (tape : List Nat) :=
  if ks.Nodup then decode (rows e ks) tape else none

def replay (e : Context n) (s : State n) (ks : List Ticket) (tape : List Nat) :
    Option (History n × State n) := do
  let batches ← read e ks tape
  return (batches,← SiteReplay.applyBatch s batches.flatten)

theorem packed {β : Type} [DecidableEq β] {see : List (Op n) → β}
    (faithful : ∀ x y, see x = see y ↔ x = y) (values : List β) :
    pack see e ks values = some tape ↔ ∃ hs, read e ks tape = some hs ∧ hs.map see = values := by
  unfold pack read
  split
  · exact BranchIndex.exact faithful (distinct e ks) values
  simp

theorem inverse {β : Type} [DecidableEq β] {see : List (Op n) → β}
    (faithful : ∀ x y, see x = see y ↔ x = y) :
    pack see e ks (hs.map see) = some tape ↔ read e ks tape = some hs := by
  unfold pack read
  split
  · exact BranchIndex.inverse faithful (distinct e ks)
  simp

theorem checked :
    read e ks tape = some hs ↔ ks.Nodup ∧ decode (rows e ks) tape = some hs := by
  unfold read
  split <;> simp_all

theorem canonical {other : List Nat} (one : read e ks tape = some hs) (two : read e ks other = some hs) :
    tape = other :=
  BranchIndex.canonical (distinct e ks) (checked.mp one).2 (checked.mp two).2

theorem size (ok : read e ks tape = some hs) :
    tape.length = cost (rows e ks) ∧ hs.length = ks.length := by
  simpa only [rows,List.length_map] using BranchIndex.size (checked.mp ok).2

theorem replay_iff :
    replay e s ks tape = some (hs,t) ↔ read e ks tape = some hs ∧
      SiteReplay.applyBatch s hs.flatten = some t := by
  simp [replay,Option.bind_eq_some_iff]

theorem range :
    (∃ tape t, replay e s ks tape = some (hs,t)) ↔ hs ∈ SiteReplay.histories e s ks := by
  rw [SiteReplay.exact]
  unfold SiteReplay.Realizable
  constructor
  · rintro ⟨code,z,done⟩
    obtain ⟨hit,ran⟩ := replay_iff.mp done
    obtain ⟨once,seen⟩ := checked.mp hit
    exact ⟨once,(SiteReplay.together once).mp (fits.mp (BranchIndex.possible.mp ⟨_,seen⟩)),z,ran⟩
  rintro ⟨once,choice,z,ran⟩
  obtain ⟨code,hit⟩ := BranchIndex.possible.mpr (fits.mpr ((SiteReplay.together once).mpr choice))
  exact ⟨code,z,replay_iff.mpr ⟨checked.mpr ⟨once,hit⟩,ran⟩⟩

theorem exists_code (ok : Rebuilt env s xs) :
    ∃ tape, replay (forget env) s (requests s xs) tape = some (payments s xs,ledger s xs) := by
  obtain ⟨mem,paid⟩ := SiteJournal.member ok
  obtain ⟨code,_,seen⟩ := range.mpr (SiteReplay.exact.mpr mem)
  exact ⟨code,replay_iff.mpr ⟨(replay_iff.mp seen).1,paid⟩⟩

theorem direct_row (ready : Ready env.model.entries env.model.table env.model.functions)
    (paid : SourceBatch.predict env key.1 key.2 = some ops) (active : ops ≠ [])
    {t : AssetIntent.Ticket} (restored : WriterBody.restore env.users key.1 key.2 = some t)
    (mode : direct t.signature.root = true) : row (forget env) key = [ops] := by
  have uniq := BranchDirect.forced ready paid active restored mode
  have nd : (row (forget env) key).Nodup := (SiteCandidates.distinct ..).sublist List.filter_sublist
  obtain ⟨hit,all⟩ := (SiteAgreement.single_iff nd).mp uniq
  exact BranchIndex.only hit all nd

end SoraSwap.BranchTape
