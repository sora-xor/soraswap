/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletSlice

namespace WalletActivity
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

/-- Gross charges, receipts and balance of an arbitrary native key
between two chronological cuts. Both endpoints can lie inside a call. -/
structure Statement (layout : Layout n) (bs : List (Batch n)) (left mid : List Tagged)
    (l z : Iroha.Ledger) (key : AssetKey) : Prop where
  clear : auxiliary debit key l mid = 0
  charges : NativeC10Debits.outgoing key l (full mid) =
    ((ops bs left mid).map layout.event).filter fun e => decide (0 < paid key e)
  debits : total debit key l (full mid) = volume (paid key) ((ops bs left mid).map layout.event)
  credits : total credit key l (full mid) =
    volume (received key) ((ops bs left mid).map layout.event) + auxiliary credit key l mid
  balance : z.amount key + volume (paid key) ((ops bs left mid).map layout.event) =
    l.amount key + volume (received key) ((ops bs left mid).map layout.event) + auxiliary credit key l mid
  quiet : Idle key l z mid ↔ key ∉ sources layout (ops bs left mid)
  outside : (∀ a i, layout.key a i ≠ key) → Idle key l z mid

theorem noDebit (path : Reconciled l mid z)
    (none : NativeC10Debits.outgoing key l (full mid) = []) : Idle key l z mid := by
  obtain ⟨_,_,_,zero⟩ := NativeC10Debits.noLoss path.replayed (path.keeps _) none
    (List.append_nil (full mid)).symm
  have eq := Native.exact_trace key path.replayed (path.keeps _)
  rw [zero,Nat.add_zero] at eq
  exact ⟨none,zero,eq,by rw [eq]; exact Nat.le_add_right ..⟩

theorem statement (path : Reconciled l mid z)
    (order : selected mid = (ops bs left mid).map layout.event)
    (zero : auxiliary debit key l mid = 0) : Statement layout bs left mid l z key := by
  have charges := NativeC10Debits.ordered path.replayed path.kind zero
  rw [order] at charges
  have none : Idle key l z mid ↔ key ∉ sources layout (ops bs left mid) := by
    rw [← WalletSources.empty_iff,← charges]
    exact ⟨fun h => h.charges,noDebit path⟩
  refine ⟨zero,charges,?_,?_,?_,none,fun outside => none.mpr (WalletSources.unmapped outside)⟩
  · rw [path.debits,order,zero,Nat.add_zero]
  · rw [path.credits,order]
  · simpa only [order,zero,Nat.add_zero] using path.balances key

/-- A signed operation at this exact position has a matching profile.
This includes multiple equal operations within or across batches. -/
def Signed (enc : Encoding) (chain : UInt16) (layout : Layout n) (p : Population)
    (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n)) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (raw : Bytes) (order : List (Option Channel))
    (left mid : List Tagged) (key : AssetKey) (id : Nat) :=
  ∀ b op, (b,op) ∈ portion bs left mid → 0 < paid key (layout.event op) →
    ∃ j req, Signer chain p s steps ps forms secrets b j req ∧
      key.account = owner enc (p.verification j) ∧ p.verification j = p.verification id ∧
      ∀ out ∈ outputs raw ps order, Protected p j out ∧ SeedIntervals.Safe (p.secret j) out

theorem tagged (signed : Signed enc chain layout p s steps bs ps forms secrets raw order left mid key id)
    (active : key ∈ sources layout (ops bs left mid)) :
    WalletHistory.posted p (batches bs left mid) id = true := by
  obtain ⟨e,hit,cost⟩ := WalletSources.mem.mp active
  obtain ⟨op,present,rfl⟩ := List.mem_map.mp hit
  obtain ⟨⟨b,op⟩,mem,rfl⟩ := List.mem_map.mp present
  obtain ⟨j,req,who,_,same,_⟩ := signed b op mem cost
  exact WalletHistory.posted_iff.mpr ⟨b,List.mem_map_of_mem mem,j,req.val,who.paid.tag,same⟩

theorem charged (signed : Signed enc chain layout p s steps bs ps forms secrets raw order left mid key id)
    (period : Statement layout bs left mid l z key)
    (used : ¬ Idle key l z mid) :
    ∃ b op, (b,op) ∈ portion bs left mid ∧ 0 < paid key (layout.event op) ∧
      ∃ j req, Signer chain p s steps ps forms secrets b j req ∧
        key.account = owner enc (p.verification j) ∧ p.verification j = p.verification id ∧
        ∀ out ∈ outputs raw ps order, Protected p j out ∧ SeedIntervals.Safe (p.secret j) out := by
  have pos := Classical.byContradiction fun none => used (period.quiet.mpr none)
  obtain ⟨e,hit,cost⟩ := WalletSources.mem.mp pos
  obtain ⟨op,present,rfl⟩ := List.mem_map.mp hit
  obtain ⟨⟨b,op⟩,mem,rfl⟩ := List.mem_map.mp present
  exact ⟨b,op,mem,cost,signed b op mem cost⟩

open Lean in
run_elab do
  for name in #[`WalletActivity.noDebit,
      `WalletActivity.statement,
      `WalletActivity.tagged,
      `WalletActivity.charged] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletActivity
