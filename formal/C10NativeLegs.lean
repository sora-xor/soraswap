/- SPDX-License-Identifier: Apache-2.0 -/
import C10NativeScope

/-! At every physical cut isolate auxiliary transfers and burns
from the intended ledger. No restriction on fee keys is needed. -/
namespace NativeLegs
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

open NativeScope (Scope Allowed replayLedger)
variable {g : Scope n} {a : Ledger.Asset} {i : Fin n} {s t : Ledger.State n}
  {l u v : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged} {xs ys : List (Ledger.Op n)}


def outgoing (key : AssetKey) (ts : List Tagged) := volume (paid key) (extras ts)
def incoming (key : AssetKey) (ts : List Tagged) := volume (received key) (extras ts)

structure Movement (m : Layout n) (s : Ledger.State n) (l : Iroha.Ledger)
    (pre : List Tagged) : Prop where
  definitions : ∀ a, l.spec (m.id a) = m.visible a (s.policy a)
  supply : ∀ a, l.supply (m.id a) + burnedBy (m.id a) (extras pre) = s.supply a
  balance : ∀ a i, l.amount (m.key a i) + outgoing (m.key a i) pre =
    s.balance a i + incoming (m.key a i) pre

theorem measured (opening : Matches layout s l) (done : Reconciled l ts v) (ok : Allowed ts)
    (order : selected ts = xs.map layout.event) (run : replayLedger s xs = some t) :
    Movement layout t v ts := by
  have fullState := NativeC10Conservation.physical done ok
  constructor
  · intro a
    rw [fullState.definitions,order,opening.spec,NativeC10Settlement.appSpec run]
  · intro a
    have change := fullState.supply (layout.id a)
    rw [fullState.destroyed,order,opening.supply] at change
    have principal := (NativeC10Settlement.principalTotals run layout a).2
    omega
  · intro a i
    have change := fullState.wallets (layout.key a i)
    obtain ⟨charge,gain⟩ := NativeScope.measures fullState.replay ok (layout.key a i)
    rw [charge,gain,order,opening.balances] at change
    have principal := (NativeC10Settlement.principalTotals run layout a).1 i
    unfold outgoing incoming
    omega

def localState (s : Ledger.State n) (bs : List (Batch n)) (pre : List Tagged) :=
  FundingLedger.book s ((bs.flatMap Batch.ops).take (selected pre).length)

structure Cut (m : Layout n) (s t : Ledger.State n) (l v u : Iroha.Ledger)
    (pre post : List Tagged) (bs : List (Batch n)) : Prop where
  first : Reconciled l pre u
  rest : Reconciled u post v
  count : (selected pre).length ≤ (bs.flatMap Batch.ops).length
  events : selected pre = ((bs.flatMap Batch.ops).take (selected pre).length).map m.event
  before : replayLedger s ((bs.flatMap Batch.ops).take (selected pre).length) =
    some (localState s bs pre)
  after : replayLedger (localState s bs pre) ((bs.flatMap Batch.ops).drop (selected pre).length) = some t
  amounts : Movement m (localState s bs pre) u pre

theorem atCut (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (used : bs ≠ []) (cut : ts = left ++ right) :
    ∃ u, Cut layout s (ledger s steps) w.numeric.ledger endStore.numeric.ledger u left right bs := by
  have span := (NativeC10WriterHistory.paired history).1
  have rep := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨u,first,rest,_⟩ := NativePosting.cut rep.accounting cut
  have valid : Allowed left := by
    intro x mem
    apply NativeC10Conservation.extra span
    rw [cut,extras,List.filter_append,List.map_append]
    exact List.mem_append_left _ mem
  have order : selected ts = (bs.flatMap Batch.ops).map layout.event := rep.ordered
  rw [cut,NativePosting.selected_append] at order
  have length := congrArg List.length order
  rw [List.length_append,List.length_map] at length
  have split := congrArg (List.take (selected left).length) order
  rw [List.take_left,← List.map_take] at split
  have total := NativeScope.again history
  rw [← List.take_append_drop (selected left).length (bs.flatMap Batch.ops),NativeScope.sequential] at total
  obtain ⟨mid,seen,later⟩ := total
  have amount := measured (NativeC10Conservation.opening span used) first valid split seen
  have exactMid := (FundingJournal.executed seen).closed
  rw [exactMid] at seen later amount
  exact ⟨u,first,rest,by omega,split,seen,later,amount⟩

theorem agreement (h : Movement layout t v ts) :
    NativeScope.agrees layout g ts ↔ NativeScope.Exact layout g t v := by
  simp only [NativeScope.agrees,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Prod.forall]
  constructor
  · rintro ⟨supply,wallets⟩
    refine ⟨h.definitions,fun a hit => ?_,fun a i hit => ?_⟩
    · simpa only [supply a hit,Nat.add_zero] using h.supply a
    · have eq := h.balance a i
      unfold incoming outgoing at eq
      rw [wallets a i hit] at eq
      exact Nat.add_right_cancel eq
  · intro same
    refine ⟨fun a hit => ?_,fun a i hit => ?_⟩
    · have eq := h.supply a
      rw [same.supply a hit] at eq
      omega
    · have eq := h.balance a i
      rw [same.balance a i hit] at eq
      exact Nat.add_left_cancel eq

open Lean in
run_elab do
  for name in #[`NativeLegs.measured,
      `NativeLegs.atCut,
      `NativeLegs.agreement] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end NativeLegs
