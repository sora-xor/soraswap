/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletHistory
import C10WalletTotals

namespace WalletBalance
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


open WalletHistory (Charge posted)
open Native (total)

structure Idle (key : AssetKey) (l u : Iroha.Ledger) (left : List Tagged) : Prop where
  charges : NativeC10Debits.outgoing key l (full left) = []
  debits : total debit key l (full left) = 0
  amount : u.amount key = l.amount key + total credit key l (full left)
  minimum : l.amount key ≤ u.amount key

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows)
    (ok : release enc protect s steps forms secrets idle texts ps rows order = some raw)
    (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))

include history ok hit account in
theorem unchanged (split : ts = left ++ right)
    (path : Reconciled w.numeric.ledger left u)
    (unused : SignerRoster.shared p (events steps) id = false ∨ posted p bs id = false) :
    Idle key w.numeric.ledger u left := by
  have free : ∀ (front : List Tagged) (flag : Bool) (e : LedgerEvent) (rest : List Tagged)
      (l : Iroha.Ledger), left = front ++ (flag,e) :: rest →
      Iroha.replay (full front) w.numeric.ledger = .ok l → debit l key e = 0 := by
    intro front flag e rest l atEvent before
    apply WalletHistory.free history ok hit account (right := rest ++ right) (flag := flag)
      _ before unused
    rw [split,atEvent,List.append_assoc,List.cons_append]
  obtain ⟨zero,amount⟩ := WalletTotals.balance path free
  exact ⟨WalletTotals.empty path free,zero,amount,by rw [amount]; exact Nat.le_add_right ..⟩

/- No layout restriction, no minimum batch count and no alignment
requirement on the position of the physical ledger split. -/
include history ok hit account in
theorem atPrefix (split : ts = left ++ right)
    (unused : SignerRoster.shared p (events steps) id = false ∨ posted p bs id = false) :
    ∃ l, Reconciled w.numeric.ledger left l ∧ Reconciled l right endStore.numeric.ledger ∧
      Idle key w.numeric.ledger l left := by
  have span := (NativeC10WriterHistory.paired history).1
  have path := NativeC10Series.replayed (NativeC10History.series span)
  obtain ⟨l,pre,post,_⟩ := NativePosting.cut path.accounting split
  exact ⟨l,pre,post,unchanged history ok hit account split pre unused⟩

structure Secured (enc : Encoding) (chain : UInt16) (layout : Layout n) (protect : Users)
    (strict : Bool) (network : Bytes) (p : Population) (s : Ledger.State n) (w endStore : Store)
    (steps : List (Step p n)) (ts : List Tagged) (bs : List (Batch n)) (ps : List Packet)
    (forms : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (rows : List Row) (raw : Bytes) (order : List (Option Channel)) : Prop where
  published : Published chain bs rows raw
  safe : ∀ out ∈ outputs raw ps order, WalletScreen.Safe p (events steps) forms secrets idle texts rows out
  profiles : ∀ id, InScope (events steps) idle rows id →
    p.verification id = EdPublic.derive (p.secret id) ∧ protect (owner enc (p.verification id)) = true
  prefixes : ∀ left rest, ts = left ++ rest →
    ∃ u, Cut layout s (ledger s steps) w.numeric.ledger endStore.numeric.ledger u left rest bs ∧
      ∀ id, InScope (events steps) idle rows id →
        (∀ a i, (layout.key a i).account = owner enc (p.verification id) →
          UserLegs.Wallet layout s bs left w.numeric.ledger u a i) ∧
        ∀ key : AssetKey, key.account = owner enc (p.verification id) →
          ((SignerRoster.shared p (events steps) id = false ∨ posted p bs id = false) →
            Idle key w.numeric.ledger u left) ∧
          ∀ flag e right, rest = (flag,e) :: right → 0 < debit u key e →
            flag = true ∧ Charge enc chain layout protect strict network p s w steps bs ps
              forms secrets raw order left key e u id

include history ok in
theorem secured (active : bs ≠ []) :
    Secured enc chain layout protect strict network p s w endStore steps ts bs ps forms secrets
      idle texts rows raw order := by
  obtain ⟨old,roster,_⟩ := WalletScreen.accepted.mp ok
  have checked := WalletRegistry.valid_iff.mp roster
  obtain ⟨published,_,prefixes⟩ := UserLegs.secured history old active
  refine ⟨published,fun _ mem => WalletScreen.guarded history ok mem,?_,?_⟩
  · intro id hit
    have mem := WalletRegistry.member.mpr hit
    exact ⟨checked.1 id mem,checked.2.1 id mem⟩
  intro left rest split
  obtain ⟨l,cut,wallets,_⟩ := prefixes _ _ split
  refine ⟨l,cut,?_⟩
  intro id hit
  refine ⟨fun a i same => wallets a i (WalletHistory.guard ok hit same),?_⟩
  intro key same
  refine ⟨unchanged history ok hit same split cut.first,?_⟩
  intro flag e right atEvent cost
  exact WalletHistory.authorized history ok hit same (split.trans (by rw [atEvent])) cut.first.replayed cost

/-- Determine the protected accounts from all steps and policies
before checking the records, including those before first use. -/
def policy (enc : Encoding) (base : Users) (steps : List (Step p n)) (idle : List Nat)
    (rows : List Row) := WalletRegistry.users enc base p (ids (events steps) idle rows)

theorem automatic {base : Users}
    (linked : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout (policy enc base steps idle rows) strict network p s w endStore steps ts bs ps rows)
    (pass : release enc (policy enc base steps idle rows) s steps forms secrets idle texts ps rows order =
      some raw)
    (active : bs ≠ []) :
    Secured enc chain layout (policy enc base steps idle rows) strict network p s w endStore steps ts bs ps
      forms secrets idle texts rows raw order := by
  exact secured linked pass active

open Lean in
run_elab do
  for name in #[`WalletBalance.unchanged,
      `WalletBalance.atPrefix,
      `WalletBalance.secured,
      `WalletBalance.automatic] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletBalance
