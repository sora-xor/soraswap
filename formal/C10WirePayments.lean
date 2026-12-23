/- SPDX-License-Identifier: Apache-2.0 -/
import C10WireOrder

namespace WirePayments
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding owner)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged full selected)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey)
open Native (debit)
open NativeC10HistoryApproval (Signer)
open WriterCredentials (outputs Protected)
open WalletRegistry (InScope)
open WalletScreen (release)
open WireList (Capture verify project)
open WireOrder (SameRequest)
open RequestSigning.Projection (Network)
open I105Readings.Projection (decode)
open AccountHeader (identifier)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)} {s : Ledger.State n} {id : Nat}
  {u : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent} {left right : List Tagged}
  {net : Network} {vs : List Capture}

/-- A ledger position counts selected operations. A receipt position counts
batches, so several different charges can share one receipt. -/
def Receipt (enc : Encoding) (chain : UInt16) (layout : Layout n) (net : Network)
    (p : Population) (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n))
    (ps : List Packet) (forms : Codecs) (secrets : Credentials) (raw : Bytes)
    (order : List (Option Channel)) (vs : List Capture) (left : List Tagged)
    (key : AssetKey) (e : LedgerEvent) (id : Nat) :=
  ∃ (k : Nat), ∃ b op cap j req,
    (WalletSlice.tagged bs)[(selected left).length]? = some (b,op) ∧
    layout.event op = e ∧ WalletSources.source layout op = some key ∧
    op ∈ b.ops ∧ bs[k]? = some b ∧ vs[k]? = some cap ∧
    WireHistory.Matched enc chain net p steps b j req cap ∧
    Signer chain p s steps ps forms secrets b j req ∧
    p.verification j = p.verification id ∧
    key.account = enc.name (identifier (p.verification id).val) ∧
    (∀ other bytes, decode other cap.frame.account = some bytes ↔
      other = chain ∧ bytes = identifier (p.verification id).val) ∧
    (∀ out ∈ outputs raw ps order, Protected p j out ∧ SeedIntervals.Safe (p.secret j) out) ∧
    ∀ us, verify chain net (project p) bs us = true →
      ∀ l : Nat, ∀ alt, us[l]? = some alt → SameRequest cap alt → l = k

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict net.bytes p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))

include history ok hit account in

theorem debitAt {flag : Bool} (verified : verify chain net (project p) bs vs = true)
    (split : ts = left ++ (flag,e) :: right)
    (prior : Iroha.replay (full left) w.numeric.ledger = .ok u)
    (cost : 0 < debit u key e) :
    flag = true ∧ WalletHistory.Charge enc chain layout protect strict net.bytes p s w steps bs ps
      forms secrets raw order left key e u id ∧
    Receipt enc chain layout net p s steps bs ps forms secrets raw order vs left key e id := by
  obtain ⟨flag,charge,b,op,pos,event,source,j,req,_,signer,_,eq,guard⟩ :=
    WalletPositions.debitAt history ok hit account split prior cost
  have occurs : b ∈ bs ∧ op ∈ b.ops := by
    obtain ⟨batch,mem,inBatch⟩ := List.mem_flatMap.mp (List.mem_of_getElem? pos)
    obtain ⟨operation,inside,same⟩ := List.mem_map.mp inBatch
    cases same
    exact ⟨mem,inside⟩
  obtain ⟨k,cap,index,slot,verifiedAt⟩ := WireList.member verified occurs.1
  have matched := WireHistory.sound history occurs.1 signer.paid verifiedAt
  refine ⟨flag,charge,k,b,op,cap,j,req,pos,event,source,occurs.2,index,slot,matched,
    signer,eq,account,?_,guard,?_⟩
  · rw [← eq]
    exact matched.identified
  · intro us pass l alt atSlot same
    exact (WireOrder.uniqueSlot (WireOrder.checked history ok) verified pass slot atSlot same).symm

open Lean in
run_elab do
  for name in #[`WirePayments.debitAt] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WirePayments
