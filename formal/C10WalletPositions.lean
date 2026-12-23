/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletActivity

namespace WalletPositions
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

open WalletSlice (tagged)
open WalletActivity (Statement Signed)
open WalletBalance (policy)

/-- Start offsets count principal events only. Every item nevertheless
has a position in the physical execution, even if calls repeat the same terms. -/
theorem indexed {i : Nat} (ordered : selected mid = (ops bs left mid).map layout.event)
    (occurs : (selected mid)[i]? = some e) :
    ∃ b op, (tagged bs)[(selected left).length + i]? = some (b,op) ∧
      (b,op) ∈ portion bs left mid ∧ layout.event op = e := by
  have bound : i < (selected mid).length := List.getElem?_eq_some_iff.mp occurs |>.choose
  rw [ordered,ops,List.getElem?_map,List.getElem?_map] at occurs
  obtain ⟨op,someOp,same⟩ := Option.map_eq_some_iff.mp occurs
  obtain ⟨⟨b,o⟩,atIndex,rfl⟩ := Option.map_eq_some_iff.mp someOp
  exact ⟨b,o,(WalletSlice.position bound).symm.trans atIndex,List.mem_of_getElem? atIndex,same⟩

/-- Link each debit to the tag at its own position, including repeated
transfers with identical terms. -/
def Located (enc : Encoding) (chain : UInt16) (layout : Layout n) (p : Population)
    (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n)) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (raw : Bytes) (order : List (Option Channel))
    (left : List Tagged) (key : AssetKey) (e : LedgerEvent) (id : Nat) :=
  ∃ b op, (tagged bs)[(selected left).length]? = some (b,op) ∧ layout.event op = e ∧
    WalletSources.source layout op = some key ∧
    ∃ j req, b.tag = some (j,req.val) ∧ Signer chain p s steps ps forms secrets b j req ∧
      key.account = owner enc (p.verification j) ∧ p.verification j = p.verification id ∧
      ∀ out ∈ outputs raw ps order, Protected p j out ∧ SeedIntervals.Safe (p.secret j) out

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))

include history ok hit account in
theorem debitAt {flag : Bool} (split : ts = left ++ (flag,e) :: right)
    (prior : Iroha.replay (full left) w.numeric.ledger = .ok u)
    (cost : 0 < debit u key e) :
    flag = true ∧ WalletHistory.Charge enc chain layout protect strict network p s w steps bs ps
      forms secrets raw order left key e u id ∧
    Located enc chain layout p s steps bs ps forms secrets raw order left key e id := by
  obtain ⟨main,approved⟩ := WalletHistory.authorized history ok hit account split prior cost
  subst flag
  have span := (NativeC10WriterHistory.paired history).1
  have run := NativeC10Series.replayed (NativeC10History.series span)
  have parts : ts = left ++ [(true,e)] ++ right := by rw [List.append_assoc]; exact split
  have ordered := WalletSlice.selected_ops parts run.ordered
  obtain ⟨b,op,index,mem,eq⟩ := indexed (i := 0) (e := e) ordered rfl
  have principal : NativeWallet.principal e := by
    apply run.accounting.kind
    rw [parts,NativePosting.selected_append,NativePosting.selected_append]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have paidBy : 0 < paid key (layout.event op) := by
    rwa [eq,← NativePosting.charge u key e principal]
  obtain ⟨j,req,who,same,privateKey⟩ := WalletSlice.signer history ok hit account mem paidBy
  exact ⟨rfl,approved,b,op,index,eq,WalletSources.positive.mpr paidBy,
    j,req,who.paid.tag,who,by rw [same,account],same,privateKey⟩

include history ok in
theorem interval (split : ts = left ++ mid ++ right) :
    ∃ l z, Reconciled w.numeric.ledger left l ∧ Reconciled l mid z ∧
      Reconciled z right endStore.numeric.ledger ∧
      selected mid = (ops bs left mid).map layout.event ∧
      ∀ id, InScope (events steps) idle rows id →
        ∀ key : AssetKey, key.account = owner enc (p.verification id) →
          Statement layout bs left mid l z key ∧
          Signed enc chain layout p s steps bs ps forms secrets raw order left mid key id ∧
          (WalletHistory.posted p (batches bs left mid) id = false → Idle key l z mid) := by
  have span := (NativeC10WriterHistory.paired history).1
  have run := NativeC10Series.replayed (NativeC10History.series span)
  have ordered := WalletSlice.selected_ops split run.ordered
  obtain ⟨l,z,pre,during,post,clear⟩ := WalletSlice.span run.accounting split
  refine ⟨l,z,pre,during,post,ordered,?_⟩
  intro id hit key account
  have free := clear key (run.zero key (WalletHistory.guard ok hit account))
  have bill := WalletActivity.statement during ordered free
  have signed : Signed enc chain layout p s steps bs ps forms secrets raw order left mid key id := by
    intro b op mem cost
    obtain ⟨j,req,who,same,privacy⟩ := WalletSlice.signer history ok hit account mem cost
    exact ⟨j,req,who,by rw [same,account],same,privacy⟩
  refine ⟨bill,signed,fun unused => bill.quiet.mpr ?_⟩
  intro present
  exact absurd (WalletActivity.tagged signed present) (by simp [unused])

open Lean in
run_elab do
  for name in #[`WalletPositions.indexed,
      `WalletPositions.debitAt,
      `WalletPositions.interval] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletPositions
