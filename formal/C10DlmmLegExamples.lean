/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmFlow
import C10CustodyExamples
import SoraSwap.DlmmLegExamples

/-! Replay the routed swap against a synthetic native ledger. The examples
contrast a temporary deficit with a prefunded return of the same size. -/
namespace NativeLegExamples
open SoraSwap
open NativePosting (Tagged full selected)
open NativeScope (agrees quiet)
open NativeCushion (check)
open LiquidityPostedExamples (funded manager unit)
open SwapIntentExamples (amount received)
open DlmmLegExamples (forward routedCut)

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 512

/-- The input of 1.25 base requires hundredths. The quote is integral. -/
def layout : NativeScale.Layout 3 :=
  { CustodyExamples.layout with spec := fun a => ⟨some (if a = 10 then 2 else 0)⟩ }

def opening : Iroha.Ledger :=
  ⟨fun a => layout.visible a.id (funded.ledger.policy a.id),
   fun k => if h : k.account.id < 3 then
      let q := funded.ledger.balance k.definition.id ⟨k.account.id,h⟩
      if q = 0 then none else some q
    else none,
   fun a => funded.ledger.supply a.id,fun a => decide (a.id < 3)⟩

theorem aligned : NativeScale.Matches layout funded.ledger opening := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_⟩
  intro a i
  simp only [Iroha.Ledger.amount,opening,layout,CustodyExamples.layout,dite_eq_left i.isLt,Fin.eta]
  split <;> simp_all

def journal : List Tagged := forward.inv.ops.map fun op => (true,layout.event op)
def watch := DlmmFlow.custodians manager

def observe (ts : List Tagged) :=
  (Iroha.replay (full ts) opening).toOption.map fun l =>
    ((l.amount (layout.key 10 0),l.amount (layout.key 11 0)),
     (l.amount (layout.key 10 1),l.amount (layout.key 11 1)),
     (l.amount (layout.key 10 2),l.amount (layout.key 11 2)))

theorem routed :
    check layout watch journal = true ∧
    (List.range 5).map (fun i => observe (journal.take i)) =
      [some ((amount,0), (amount,10 * unit), (0,0)),
       some ((0,0), (amount,10 * unit), (amount,0)),
       some ((0,0), (2 * amount,10 * unit), (0,0)),
       some ((0,0), (2 * amount,8 * unit), (0,received)),
       some ((0,received), (2 * amount,8 * unit), (0,0))] := by
  repeat constructor <;> decide +kernel

def outward : Tagged := (false,.move (layout.key 10 2) (layout.key 10 0) unit)
def inward : Tagged := (false,.move (layout.key 10 0) (layout.key 10 2) unit)
def early := journal.take 1 ++ [outward]
def restored := early ++ [inward] ++ journal.drop 1
def prepaid := [inward,outward] ++ journal

theorem transient :
    observe early = some ((unit,0), (amount,10 * unit), (amount - unit,0)) ∧
    observe restored = observe journal ∧ selected restored = selected journal ∧
    agrees layout watch restored = true ∧ check layout watch restored = false := by
  repeat constructor <;> decide +kernel

theorem returned :
    observe [inward] = some ((amount - unit,0), (amount,10 * unit), (unit,0)) ∧
    observe prepaid = observe journal ∧ selected prepaid = selected journal ∧
    agrees layout watch prepaid = true ∧ quiet layout watch prepaid = false ∧
    check layout watch prepaid = true := by
  repeat constructor <;> decide +kernel

def calls := [PostedHistory.batch forward]

/-- The refund restores the closing balances but fails to protect the
1.25 base owed by the router at the first cut. -/
theorem uncovered :
    ¬NativeCushion.Covered layout watch funded.ledger calls opening restored := by
  intro covers
  have seen := transient.1
  unfold observe at seen
  cases run : Iroha.replay (full early) opening with
  | error _ => rw [run] at seen; contradiction
  | ok l =>
    have le := covers early ([inward] ++ journal.drop 1) rfl l run 10 2 (by decide)
    change (routedCut 1).balance 10 2 ≤ l.amount (layout.key 10 2) at le
    have atRouter : (routedCut 1).balance 10 2 = amount := rfl
    rw [run] at seen
    have amt := congrArg (fun b => b.2.2.1) (Option.some.inj seen)
    change l.amount (layout.key 10 2) = amount - unit at amt
    rw [amt,atRouter] at le
    exact (by decide +kernel : ¬amount ≤ amount - unit) le

/-- A loss after the last principal transfer also fails the check. -/
theorem terminal :
    let last : Tagged := (false,.move (layout.key 11 1) (layout.key 11 0) unit)
    observe (journal ++ [last]) = some ((0,3 * unit), (2 * amount,7 * unit), (0,0)) ∧
    check layout watch (journal ++ [last]) = false := by
  repeat constructor <;> decide +kernel

/-- The accepted prefunding trace covers the principal book at every
native prefix, including both movements before the first transfer. -/
theorem covered :
    NativeCushion.Covered layout watch funded.ledger calls opening prepaid := by
  intro pre post cut l pass a i hit
  have eq : selected prepaid = forward.inv.ops.map layout.event := rfl
  rw [cut,NativePosting.selected_append] at eq
  have split := congrArg (List.take (selected pre).length) eq
  rw [List.take_left,← List.map_take] at split
  have kind (e) (mem : e ∈ selected pre) : NativeWallet.principal e := by
    rw [split] at mem
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp mem
    cases op with | mk _ act => cases act <;> trivial
  have aux : NativeScope.Allowed pre := by
    intro e mem
    have ok : e ∈ NativePosting.extras prepaid := by
      rw [cut,NativePosting.extras,List.filter_append,List.map_append]
      exact List.mem_append_left _ mem
    change e ∈ [inward.2,outward.2] at ok
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl <;> trivial
  have rep : NativePosting.Reconciled opening pre l := by
    refine NativePosting.account pass ?_ kind
    intro d e mem
    have full : e ∈ NativePosting.full prepaid := by
      rw [cut,NativePosting.full,List.map_append]
      exact List.mem_append_left _ mem
    change e ∈ inward.2 :: outward.2 :: selected journal at full
    rcases List.mem_cons.mp full with rfl|mem'
    · rfl
    rcases List.mem_cons.mp mem' with rfl|mem''
    · rfl
    have : e ∈ forward.inv.ops.map layout.event := mem''
    obtain ⟨op,_,rfl⟩ := List.mem_map.mp this
    cases op with | mk _ act => cases act <;> rfl
  have run : NativeScope.replayLedger funded.ledger forward.inv.ops =
      some DlmmLegExamples.routedState.ledger := rfl
  rw [← List.take_append_drop (selected pre).length forward.inv.ops,NativeScope.sequential] at run
  obtain ⟨mid,before,_⟩ := run
  have movement := NativeLegs.measured aligned rep aux split before
  rw [(FundingJournal.executed before).closed] at movement
  exact (NativeCushion.lower movement a i).mpr
    (NativeCushion.checked.mp returned.2.2.2.2.2 pre post cut a i hit)

open Lean in
run_elab do
  for name in #[`NativeLegExamples.aligned,
      `NativeLegExamples.routed,
      `NativeLegExamples.transient,
      `NativeLegExamples.returned,
      `NativeLegExamples.uncovered,
      `NativeLegExamples.terminal,
      `NativeLegExamples.covered] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end NativeLegExamples
