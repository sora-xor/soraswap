/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchReplay
import SoraSwap.BranchCuts

/-! Reconcile the flat native trace with signed requests. The reader
receives the ordered events, without per-request separators. The proof
of origin uses the existing checked native capture and fee conditions. -/
namespace SoraSwap.NativeBranchStream
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeContinuity (Window)
open NativeShared (Limit)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open PostedHistory (Policy posted Batch)
open SourceBatch (Inputs)
open SiteCandidates (forget Context)
open SignerTimeline (Population)
open MultiSigner (Step ledger)
open SiteJournal (payments)
open SourceReplay (requests)
open SourceStatement (actual project finish Statement)
open BranchPartition (Compatible)
open Ledger (Op Asset)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {d : Policy n} {window : Window n} {env : Inputs n}
    {s : Ledger.State n} {xs l r : List (Step p n)} {m : Layout n} {w z : Store}
    {out : Record} {limits : List (Limit n)} {tape code : List Nat}

def log (out : Record) := trace (NativeSlice.rows out.groups)

def flat (out : Record) := (log out).filter relevant

def recover (m : Layout n) (e : Context n) (ks : List RequestBook.Ticket)
    (events : List LedgerEvent) := BranchBalances.operations m.event e ks (events.filter relevant)

def read (m : Layout n) (e : Context n) (ks : List RequestBook.Ticket)
    (events : List LedgerEvent) := BranchPartition.read m.event e ks (events.filter relevant)

def rank (m : Layout n) (e : Context n) (ks : List RequestBook.Ticket) (out : Record) :=
  BranchPartition.extract m.event e ks (flat out) (NativeBranchCapture.events out)

theorem ordered (h : NativeBranchReplay.Result d window env s xs m w z out limits tape) :
    flat out = (payments s xs).flatten.map m.event := by
  let fallback : RequestBook.Ticket → SourceScope.Defaults n := fun k =>
    let t : AssetIntent.Ticket := ⟨k.1,k.2,"","","",⟨"",[]⟩,[]⟩
    ⟨window.venue t,window.basket t⟩
  have evidence := (h.original fallback).physical
  exact evidence.ordered _ evidence.batches

theorem compatible (h : NativeBranchReplay.Result d window env s xs m w z out limits tape) :
    Compatible m.event (forget env) (requests s xs) (flat out) (payments s xs) :=
  BranchPartition.original.mpr
    ⟨⟨tape,(BranchTape.replay_iff.mp h.exact.exact).1⟩,(ordered h).symm⟩

theorem issue (h : NativeBranchReplay.Result d window env s xs m w z out limits tape) :
    rank m (forget env) (requests s xs) out = some code ↔
      read m (forget env) (requests s xs) (log out) code = some (payments s xs) := by
  rw [rank,h.aligned]
  exact BranchPartition.inverse (NativeOperationOrder.event m)

structure Certificate (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n))
    (m : Layout n) (out : Record) (tape code : List Nat) : Prop where
  inputs : Compatible m.event (forget env) (requests s xs) (flat out) (payments s xs)
  extracted : rank m (forget env) (requests s xs) out = some code
  recovered : read m (forget env) (requests s xs) (log out) code = some (payments s xs)
  replay : BranchPartition.replay m.event (forget env) s (requests s xs) (flat out) code =
    some (payments s xs,ledger s xs)
  length : code.length ≤ tape.length
  bound : code.length ≤ ((posted s xs).filter fun b => !BranchDirect.direct b.name).length
  movements : recover m (forget env) (requests s xs) (log out) = some (payments s xs).flatten
  closing : BranchBalances.apply m.event (forget env) (requests s xs) (flat out) s =
    some (ledger s xs)
  statement : ∀ who asset,
    BranchBalances.statement m.event (forget env) (requests s xs) (flat out) who asset
      (s.balance asset who) = some ⟨actual s xs who asset,(ledger s xs).balance asset who⟩
  protectedKeys : ∀ k ∈ requests s xs, SharedSafety.Protected xs k.1

theorem granted (h : NativeBranchReplay.Result d window env s xs m w z out limits tape) :
    ∃ code, Certificate env s xs m out tape code := by
  have valid := compatible h
  obtain ⟨code,hit⟩ := BranchPartition.readable.mpr valid
  have seen := BranchBalances.recovered (NativeOperationOrder.event m) valid
  have paid := (BranchTape.replay_iff.mp h.exact.exact).2
  have short := BranchPartition.bound hit
  rw [← h.exact.length] at short
  have complete := (h.cuts xs [] (List.append_nil _).symm).1
  refine ⟨code,valid,(issue h).mpr hit,hit,BranchPartition.replay_iff.mpr ⟨hit,paid⟩,
    short,Nat.le_trans short h.exact.bound,seen,?_,?_,complete.key⟩
  · rw [BranchBalances.apply,seen,Option.bind_some]
    exact paid
  · intro who asset
    have totals := h.exact.wallet who asset
    rw [BranchArchive.report,(BranchTape.replay_iff.mp h.exact.exact).1] at totals
    rw [BranchBalances.statement,seen]
    exact totals

theorem Certificate.canonical (h : Certificate env s xs m out tape code) (other : List Nat) :
    read m (forget env) (requests s xs) (log out) other = some (payments s xs) ↔ other = code := by
  constructor
  · intro ok
    exact (BranchPartition.disclosure (NativeOperationOrder.event m) ok h.recovered).mpr rfl
  · rintro rfl; exact h.recovered

theorem Certificate.noRanks (h : Certificate env s xs m out tape code) :
    code = [] ↔ ∀ hs, Compatible m.event (forget env) (requests s xs) (flat out) hs →
      hs = payments s xs := by
  rw [eq_comm,← h.canonical,read,BranchPartition.unique]
  exact and_iff_right h.inputs

end SoraSwap.NativeBranchStream

