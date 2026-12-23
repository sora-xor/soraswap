/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletSources

namespace WalletSlice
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

/-- Preserve the posting batch of every operation, including repeated
equal operations, so the slice carries the actual signing tags. -/
def tagged (bs : List (Batch n)) :=
  bs.flatMap fun b => b.ops.map fun op => (b,op)

def portion (bs : List (Batch n)) (left mid : List Tagged) :=
  ((tagged bs).drop (selected left).length).take (selected mid).length

def ops (bs : List (Batch n)) (left mid : List Tagged) := (portion bs left mid).map Prod.snd
def batches (bs : List (Batch n)) (left mid : List Tagged) := (portion bs left mid).map Prod.fst

theorem project (bs : List (Batch n)) : (tagged bs).map Prod.snd = bs.flatMap Batch.ops := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [tagged,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def] at *
    simpa using ih

theorem member (hit : (b,op) ∈ portion bs left mid) : b ∈ bs ∧ op ∈ b.ops := by
  have all := List.mem_of_mem_drop (List.mem_of_mem_take hit)
  obtain ⟨c,mem,used⟩ := List.mem_flatMap.mp all
  obtain ⟨x,inside,same⟩ := List.mem_map.mp used
  cases same
  exact ⟨mem,inside⟩

theorem position {i : Nat} (bound : i < (selected mid).length) :
    (portion bs left mid)[i]? = (tagged bs)[(selected left).length + i]? := by
  rw [portion,List.getElem?_take,List.getElem?_drop,ite_eq_left bound]

theorem selected_ops (split : ts = left ++ mid ++ right)
    (whole : selected ts = NativeC10Series.entries layout bs) :
    selected mid = (ops bs left mid).map layout.event := by
  rw [ops,portion,List.map_take,List.map_drop,project,List.map_take,List.map_drop]
  rw [NativeC10Series.entries] at whole
  rw [← whole,split,NativePosting.selected_append,NativePosting.selected_append,
    List.append_assoc,List.drop_left,List.take_left]

theorem span (path : Reconciled w.numeric.ledger ts endStore.numeric.ledger)
    (split : ts = left ++ mid ++ right) :
    ∃ l z, Reconciled w.numeric.ledger left l ∧ Reconciled l mid z ∧
      Reconciled z right endStore.numeric.ledger ∧
      ∀ k, auxiliary debit k w.numeric.ledger ts = 0 → auxiliary debit k l mid = 0 := by
  obtain ⟨z,first,post,sum⟩ := NativePosting.cut path split
  obtain ⟨l,pre,during,sub⟩ := NativePosting.cut first (show left ++ mid = _ from rfl)
  refine ⟨l,z,pre,during,post,?_⟩
  intro k clear
  have x := sum debit k
  have y := sub debit k
  omega

/-- Use the exact posted occurrence to identify the signer. An unrelated
signature elsewhere in the history cannot supply the tag. -/
theorem signer (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))
    (inside : (b,op) ∈ portion bs left mid)
    (cost : 0 < paid key (layout.event op)) :
    ∃ j req, Signer chain p s steps ps forms secrets b j req ∧
      p.verification j = p.verification id ∧
      ∀ out ∈ outputs raw ps order, Protected p j out ∧ SeedIntervals.Safe (p.secret j) out := by
  have run := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series run)
  obtain ⟨occurs,used⟩ := member inside
  obtain ⟨j,req,bill,matchKey⟩ := path.witness b occurs
  have payer := matchKey op used key cost (WalletHistory.guard ok hit account)
  have accepted := (WalletScreen.accepted.mp ok).1
  have who := NativeC10HistoryApproval.signer run
    (WriterCredentials.accepted.mp accepted).2.1 occurs bill.tag
  exact ⟨j,req,who,WalletHistory.matching ok hit who (payer.symm.trans account),
    fun _ mem => (WalletScreen.guarded history ok mem).profiles j (.inl who.used)⟩

open Lean in
run_elab do
  for name in #[`WalletSlice.project,
      `WalletSlice.member,
      `WalletSlice.position,
      `WalletSlice.selected_ops,
      `WalletSlice.span,
      `WalletSlice.signer] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletSlice
