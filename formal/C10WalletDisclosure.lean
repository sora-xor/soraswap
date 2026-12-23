/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletPositions

namespace WalletDisclosure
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

variable {s : Ledger.State n} {id : Nat}
  {u : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged}
open NativeLegs (Cut localState incoming outgoing)
open NativeC10HistoryApproval (Authorized Signer)
open WriterCredentials (Confidential outputs Protected)
open NativeOwnerRules (owner)

open WalletRegistry (ids InScope)
open WalletScreen (release)

variable {mid : List Tagged} {l z : Iroha.Ledger}
  {b : Batch n} {op : Ledger.Op n}

open WalletSlice (ops portion batches)
open WalletSources (sources)
open Native (total)
open WalletBalance (Idle)

open WalletActivity (Statement)

/-- This observation includes amounts and ordered charges. It excludes
the surrounding requests, profile indices and signer records. -/
structure View where
  opening : Nat
  charged : List LedgerEvent
  debits : Nat
  credits : Nat
  closing : Nat

def observe (key : AssetKey) (l z : Iroha.Ledger) (mid : List Tagged) : View :=
  ⟨l.amount key, NativeC10Debits.outgoing key l (full mid), total debit key l (full mid),
    total credit key l (full mid), z.amount key⟩

/-- Reconstruct this observation without access to the credentials,
batch tags, replay states, auxiliary event list or request bodies. -/
def render (layout : Layout n) (key : AssetKey) (xs : List (Ledger.Op n))
    (opening extra : Nat) : View :=
  let es := xs.map layout.event
  let spent := volume (paid key) es
  let receipts := volume (received key) es + extra
  ⟨opening, es.filter fun e => decide (0 < paid key e), spent, receipts, opening + receipts - spent⟩

theorem reconstructed (bill : Statement layout bs left mid l z key) :
    observe key l z mid =
      render layout key (ops bs left mid) (l.amount key) (auxiliary credit key l mid) := by
  have eq := bill.balance
  simp only [observe,render,bill.charges,bill.debits,bill.credits,View.mk.injEq,true_and]
  omega

theorem projected :
    ops bs left mid =
      ((bs.flatMap Batch.ops).drop (selected left).length).take (selected mid).length := by
  rw [ops,portion,List.map_take,List.map_drop,WalletSlice.project]

/-- Batch boundaries and tags may differ. The auxiliary credit
aggregate must be fixed separately from the principal operations. -/
theorem independent {other : List (Batch n)} {before segment : List Tagged} {a b : Iroha.Ledger}
    (first : Statement layout bs left mid l z key)
    (second : Statement layout other before segment a b key)
    (same : bs.flatMap Batch.ops = other.flatMap Batch.ops)
    (offset : (selected left).length = (selected before).length)
    (size : (selected mid).length = (selected segment).length)
    (opening : l.amount key = a.amount key)
    (extra : auxiliary credit key l mid = auxiliary credit key a segment) :
    observe key l z mid = observe key a b segment := by
  rw [reconstructed first,reconstructed second,projected,projected,same,offset,size,opening,extra]

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))

include history ok hit account in
theorem derived (split : ts = left ++ mid ++ right)
    (before : Iroha.replay (full left) w.numeric.ledger = .ok l)
    (during : Iroha.replay (full mid) l = .ok z) :
    observe key l z mid = render layout key
      (((bs.flatMap Batch.ops).drop (selected left).length).take (selected mid).length)
      (l.amount key) (auxiliary credit key l mid) := by
  obtain ⟨_,_,first,next,_,_,statements⟩ := WalletPositions.interval history ok split
  cases Except.ok.inj (before.symm.trans first.replayed)
  cases Except.ok.inj (during.symm.trans next.replayed)
  rw [reconstructed (statements id hit key account).1,projected]

open Lean in
run_elab do
  for name in #[`WalletDisclosure.reconstructed,
      `WalletDisclosure.projected,
      `WalletDisclosure.independent,
      `WalletDisclosure.derived] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletDisclosure
