/- SPDX-License-Identifier: Apache-2.0 -/
import C10Publication
import C10GrantAddress
import SoraSwap.GrantBook
import SoraSwap.LifeHistory

/-! One C10 receipt checks the signed guest call, deployed images and
the live branch of the grant chain at every operation. Use strict native
debit checks. Derive the local authorization column from that receipt. -/
namespace GrantRecord
open SoraSwap
open StateRoot (Bytes)
open CodeC10HostQueue (Input Effect)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open CodeC10Events (Event)
open NativeC10Payment (configured)
open NativeC10Authority (Invocation path)
open NativeC10Registry (observe)
open NativeC10Identity (Snapshot)
open NativeC10Package (Record)
open NativeProgram (Store)
open GrantBook (Claim Column)

structure Env (n : Nat) where
  enc : NativeOwnerRules.Encoding
  chain : UInt16
  layout : NativeScale.Layout n
  protect : NativeC10Consent.Users
  network : Bytes
  clock : LifeClock.Capture

structure Tx (n : Nat) where
  ctx : NativeC10Registry.Context
  history : NativeC10Controller.History
  states : NativeC10Registry.Capture
  invocation : Invocation
  limits : NativeC10Consent.Limits
  domains : NativeC10Routing.Domains
  run : Run n Word
  host : List (Input n)
  view : NativeC10Privacy.View n
  captures : List (List NativeC10Route.Site)
  names : CodePublicFrame.Names n
  literals : CodeC10Exposure.Literals

variable {n : Nat}

structure Result (n : Nat) where
  calls : List NativeProgram.Call
  rows : List NativeDirect.Row
  log : List Iroha.LedgerEvent
  call : MultiSigner.Call n
  approval : AssetPermit.Approval n
  request : CanonicalRequest.Accepted

def Issued (env : Env n) (tx : Tx n) (s t : Store) (z : Result n) :=
  Record compiled registryCodes bundle targetCalls signingBytes tx.ctx tx.history tx.states
    tx.invocation env.enc env.chain env.layout env.protect tx.limits true tx.domains s t
    tx.run tx.host tx.view tx.captures tx.names tx.literals z.calls z.rows z.log
    z.call z.approval z.request

def verify (env : Env n) (tx : Tx n) (s : Store) (query : Option CodeC10Queue.Catalog)
    (fees : CodeC10HostQueue.Pricing n) (queue : CodeC10HostQueue.State n) :=
  decide (tx.run.d.network = env.network) &&
    NativeC10Package.verify compiled registryCodes targetCalls tx.ctx tx.history tx.states
      tx.invocation env.enc env.chain env.layout env.protect tx.limits true tx.domains s
      query fees queue tx.names tx.literals tx.captures tx.run tx.host tx.view

def claim (i : Invocation) (event : Event Word String) (e : Effect n) : Option Claim := do
  let frames ← path i e.origin
  let leaf ← frames.getLast?
  return ⟨GrantBook.site event,e.origin,GrantAddress.account leaf.address⟩

def column (tx : Tx n) : Column :=
  tx.run.calls.zipWith (claim tx.invocation) tx.view.host.rows

def registry (env : Env n) (tx : Tx n) :=
  configured compiled registryCodes tx.ctx env.enc tx.history

def read (env : Env n) (tx : Tx n) :=
  observe compiled registryCodes (registry env tx) env.enc tx.states

variable {env : Env n} {tx : Tx n} {s t : Store} {z : Result n}

theorem issued {query fees queue}
    (catalog : tx.invocation.catalog = selectors)
    (checked : CodeC10Exposure.Checked compiled bundle tx.names tx.literals tx.run)
    (events : tx.host.map Input.event = tx.run.calls)
    (ready : CodeC10HostBatch.prepared tx.run.d.resolve tx.host)
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change queue.queued)
    (start : s.consistent) (prior : NativeScale.Matches env.layout tx.run.s s.numeric.ledger)
    (aligned : NativePolicy.Aligned env.layout tx.run.s s)
    (seen : ∀ hs ∈ tx.captures, ∀ h ∈ hs, NativeC10Route.Reached compiled h)
    (ok : verify env tx s query fees queue = true) :
    tx.run.d.network = env.network ∧ ∃ t z, Issued env tx s t z := by
  obtain ⟨network,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,cs,rs,log,call,a,req,proof⟩ :=
    paymentReceipts catalog checked events ready valid start prior aligned seen pass
  exact ⟨of_decide_eq_true network,v,⟨cs,rs,log,call,a,req⟩,proof⟩

theorem atRow {event : Event Word String} {e : Effect n} {parents : List Snapshot}
    {leaf : Snapshot} {j : Nat}
    (atEvent : tx.run.calls[j]? = some event)
    (atEffect : tx.view.host.rows[j]? = some e)
    (grant : path tx.invocation e.origin = some (parents ++ [leaf])) :
    (column tx)[j]? = some (some ⟨GrantBook.site event,e.origin,GrantAddress.account leaf.address⟩) := by
  simp [column,List.getElem?_zipWith,atEvent,atEffect,claim,grant]

end GrantRecord

open Lean in
run_elab do
  for name in #[
      `GrantRecord.issued,
      `GrantRecord.atRow] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
