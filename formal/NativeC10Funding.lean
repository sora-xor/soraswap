/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Operations
import SoraSwap.FundingReport

/-! Attach each principal funding path to the chronological native
record and browser-approved instruction at precisely that index. Keep
the native accounting for auxiliary debits and credits separate. -/
namespace SoraSwap.NativeC10Funding
open CodeC10Policy (Loaded)
open NativeC10Consent (Users)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open PostedHistory (Batch)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open CodeC10Privacy (Packet)
open SigningFiles (Bytes)
open NativePosting (Tagged selected)
open NativeC10History (Span verify)
open NativeC10Series (entries)
open NativeC10Operations (Explained)
open NativeC10Conservation (Closing)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open FundingReport (Report Effect)
open FundingJournal (Journal)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {users : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}

def principal (bs : List (Batch n)) := bs.flatMap Batch.ops

theorem sequence
    (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps) :
    Journal s (ledger s steps) (principal bs) := by
  induction runs with
  | nil => exact FundingJournal.empty _
  | cons record _ _ ih =>
    rw [SharedSeries.ledger_append]
    exact FundingJournal.append (FundingJournal.executed record.receipt.browser.executed) ih

structure Audited (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (users : Users) (strict : Bool) (network : Bytes) (p : Population)
    (s : Ledger.State n) (w v : Store) (steps : List (Step p n)) (ts : List Tagged)
    (bs : List (Batch n)) (ps : List Packet) (c : Codecs) (secrets : Credentials) : Prop where
  posted : Report s (ledger s steps) (principal bs)
  closing : bs ≠ [] → Closing m w v ts (ledger s steps)
  order : selected ts = (principal bs).map m.event
  length : (selected ts).length = (principal bs).length
  position : ∀ i o, (principal bs)[i]? = some o →
    (selected ts)[i]? = some (m.event o) ∧ Effect s (ledger s steps) (principal bs) i o ∧
    Explained files codes bundle table messages enc chain m users strict network p s steps bs ps c
      secrets ((selected ts).take i) (m.event o) ((selected ts).drop (i+1))

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) :=
  ∀ {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {users : Users} {strict : Bool}
    {network : Bytes} {p : Population} {s : Ledger.State n} {w v : Store}
    {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
    {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String},
    Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps →
    verify enc s steps c secrets idle texts ps = true →
    Audited files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps c secrets

theorem sound (ops : NativeC10Operations.Sound files codes bundle table messages) :
    Sound files codes bundle table messages := by
  intro n enc chain m users strict network p s w v steps ts bs ps c secrets idle texts runs pass
  have report := FundingReport.report (sequence runs)
  have order := (NativeC10Series.replayed (NativeC10History.series runs)).ordered
  refine ⟨report,NativeC10Conservation.closing runs,order,by rw [order,entries,List.length_map]; rfl,?_⟩
  intro i o hit
  have atRow : (selected ts)[i]? = some (m.event o) := by
    rw [order,entries,List.getElem?_map,show (bs.flatMap Batch.ops)[i]? = some o from hit]
    rfl
  refine ⟨atRow,report.each i o hit,(ops runs pass).1 _ _ _ ?_⟩
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp atRow
  have split := List.take_append_drop i (selected ts)
  rw [List.drop_eq_getElem_cons lt,h] at split
  exact order.symm.trans split.symm

end SoraSwap.NativeC10Funding
