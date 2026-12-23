/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchGroups
import NativeOperationOrder
import SoraSwap.BranchReader

/-!
Reduce the ordered native principal groups to private branch choices.
Every payload, including a forced one, must equal the whole predicted
event list. Erasing labels here is justified only on a checked capture.
An arbitrary supplied record is not evidence of authorization.
-/
namespace SoraSwap.NativeBranchCapture
open BranchTape (pack read)
open BranchArchive (Recorded)
open NativeCompact (Record)
open NativeScale (Layout)
open NativeSlice (orders)
open NativeOperationOrder (word)
open SiteCandidates (Context forget)
open SiteJournal (payments)
open SourceReplay (requests Rebuilt)
open RequestBook (Ticket)
open MultiSigner (Step)
open SignerTimeline (Population)
open Ledger (Op State)
open SourceBatch (Inputs)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {env : Inputs n} {s : State n} {xs : List (Step p n)}
  {out : Record} {m : Layout n} {e : Context n} {ks : List Ticket}
  {tape : List Nat} {hs : SiteReplay.History n}

def events (out : Record) : List (List LedgerEvent) := (orders out.groups).map Prod.snd

def extract (m : Layout n) (e : Context n) (ks : List Ticket) (out : Record) :=
  pack (List.map m.event) e ks (events out)

def Aligned (m : Layout n) (out : Record) (s : State n) (xs : List (Step p n)) :=
  events out = (payments s xs).map (List.map m.event)

theorem extract_iff :
    extract m e ks out = some tape ↔
      ∃ batches, read e ks tape = some batches ∧
        batches.map (List.map m.event) = events out :=
  BranchTape.packed (word m) _

theorem exact (aligned : Aligned m out s xs) :
    extract m (forget env) (requests s xs) out = some tape ↔ Recorded env s xs tape := by
  rw [extract,aligned]
  exact BranchTape.inverse (word m)

theorem exists_code (aligned : Aligned m out s xs) (ok : Rebuilt env s xs) :
    ∃ tape, extract m (forget env) (requests s xs) out = some tape := by
  obtain ⟨code,ran⟩ := BranchTape.exists_code ok
  exact ⟨code, (exact aligned).mpr (BranchTape.replay_iff.mp ran).1⟩

theorem disclose {other : Record} {second : List Nat}
    (first : extract m e ks out = some tape) (next : extract m e ks other = some second) :
    tape = second ↔ events out = events other := by
  constructor
  · intro same
    subst second
    obtain ⟨one,read₁,eq₁⟩ := extract_iff.mp first
    obtain ⟨two,read₂,eq₂⟩ := extract_iff.mp next
    rw [← eq₁,← eq₂,Option.some.inj (read₁.symm.trans read₂)]
  intro same
  unfold extract at first next
  rw [same] at first
  exact Option.some.inj (first.symm.trans next)

theorem independent {other : Context n} {otherRecord : Record}
    (counts : PathCounts.Checked e.entries e.table) (same : BranchReader.Same e other ks)
    (groups : events out = events otherRecord) :
    extract m e ks out = extract m other ks otherRecord := by
  rw [extract,extract,groups,pack,pack,BranchReader.preserved counts same]

theorem agree (hit : extract m e ks out = some tape) (calculated : read e ks tape = some hs) :
    hs.map (List.map m.event) = events out := by
  obtain ⟨a,seen,eq⟩ := extract_iff.mp hit
  exact (Option.some.inj (seen.symm.trans calculated)) ▸ eq

/-- Binding the event lists by the compact value is valid only if extraction
    succeeds. The matching relation includes the batch boundaries. -/
theorem match_iff (made : extract m e ks out = some tape) :
    read e ks tape = some hs ↔ hs.map (List.map m.event) = events out := by
  refine ⟨agree made,fun eq => ?_⟩
  apply (BranchTape.inverse (word m)).mp
  rw [eq]
  exact made

end SoraSwap.NativeBranchCapture
