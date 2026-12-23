/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperation

/-! Reconcile the exact principal ledger on both sides of a recorded
event to the measured opening cells and the physical prefix and suffix. -/
namespace SoraSwap.NativeOperationAmounts
open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open SignerTimeline (Population)
open MultiSigner (Step)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

open NativePrivateRelease (Inspection)
open InlineEnrollment (Provided)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : Inspection}

open NativeOperation (Receipt)
open NativeFundingPeak (quantity flow summary)
open FundingLedger (amount Cell)
open FundingPlan (total close)
open PostedLeg (log)
open MultiSigner (ledger)

variable {i : Nat} {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

def Order (d : Settings n) (s : Ledger.State n) (bs : List (Block p n)) (os : List Record) :=
  (events os).filter relevant = NativeScale.events d.layout (log s (steps bs))

structure Reconciled (d : Settings n) (w z : Store) (pre : List LedgerEvent)
    (e : LedgerEvent) (post : List LedgerEvent) (u v : Ledger.State n) (c : Cell n) : Prop where
  prefixFunded : (total (flow d.layout c) pre).need ≤ quantity d.layout w.numeric.ledger c
  opening : amount u c = close (total (flow d.layout c) pre) (quantity d.layout w.numeric.ledger c)
  enough : (flow d.layout c e).need ≤ amount u c
  equation : amount v c + (flow d.layout c e).need = amount u c + (flow d.layout c e).left
  suffixFunded : (total (flow d.layout c) post).need ≤ amount v c
  closing : quantity d.layout z.numeric.ledger c = close (total (flow d.layout c) post) (amount v c)

theorem prior (ordered : Order d s bs os)
    (proof : Receipt table fs d plans s bs xs os i pre e post root op u v) :
    pre.filter relevant = NativeScale.events d.layout ((log s (steps bs)).take i) := by
  have split := proof.event.cut
  unfold Order at ordered
  rw [split,List.filter_append] at ordered
  have eq := congrArg (List.take i) ordered
  rw [← proof.event.rank,List.take_left,proof.event.rank] at eq
  simpa only [NativeScale.events,List.map_take] using eq

theorem next (proof : Receipt table fs d plans s bs xs os i pre e post root op u v)
    (c : Cell n) :
    (flow d.layout c e).need ≤ amount u c ∧
      amount v c + (flow d.layout c e).need = amount u c + (flow d.layout c e).left := by
  have after := proof.frames.after
  rw [List.take_add_one,proof.frames.row,Option.toList_some,AssetReplay.append,proof.frames.before,
    Option.bind_some,AssetReplay.cons] at after
  obtain ⟨t,step,done⟩ := Option.bind_eq_some_iff.mp after
  change some t = some v at done
  cases done
  have delta := OperationDelta.step_iff.mpr step
  rw [← proof.native,NativeFundingPeak.principal]
  cases c with
  | balance a j =>
    by_cases eq : a = op.asset
    · subst a
      simpa [FundingLedger.change,amount] using delta.balance j
    · simp [FundingLedger.change,eq,amount,(delta.frame a eq).2.2,FundingPlan.empty]
  | supply a =>
    by_cases eq : a = op.asset
    · subst a
      simpa [FundingLedger.change,amount] using delta.supply
    · simp [FundingLedger.change,eq,amount,(delta.frame a eq).2.1,FundingPlan.empty]

theorem reconcile (ordered : Order d s bs os)
    (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (proof : Receipt table fs d plans s bs xs os i pre e post root op u v)
    (c : Cell n) (full : NativeFundingReport.Balances d.layout w z os c) :
    Reconciled d w z pre e post u v c := by
  have opening : amount u c =
      close (total (flow d.layout c) pre) (quantity d.layout w.numeric.ledger c) := by
    rw [NativeFundingPeak.correspondence initial,NativeFundingPeak.filtered,prior ordered proof,
      NativeScale.events,NativeFundingPeak.mapped]
    have result := FundingHistory.posted proof.frames.before
    rw [result.closing,FundingLedger.result]
  have yes := full.covered
  have done := full.final
  rw [summary,proof.event.cut,FundingPlan.append,FundingPlan.total] at yes done
  obtain ⟨enough,later⟩ := FundingPlan.funded.mp yes
  rw [FundingPlan.settle yes,FundingPlan.settle later,← opening] at done
  rw [← opening] at later
  obtain ⟨paid,eq⟩ := next proof c
  have balance : close (flow d.layout c e) (amount u c) = amount v c := by
    unfold close
    omega
  rw [balance] at done
  rw [FundingPlan.funded,balance] at later
  exact ⟨enough,opening,paid,eq,later.2,done⟩

end SoraSwap.NativeOperationAmounts
