/- SPDX-License-Identifier: Apache-2.0 -/
import C10WirePayments
import C10WireTrace

namespace WireTaira
open SoraSwap
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding owner)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged full selected)
open MultiSigner (Step events)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey)
open Native (debit)
open WriterCredentials (Protected)
open WalletRegistry (InScope)
open WalletScreen (release)
open WireList (Capture verify project)
open ClientIdentity (Present Request Canonical)
open WireNetwork (taira)
open WireTrace (trace browser)
open WirePrivacy (audit joined)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store}
  {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
  {rows : List Row} {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)} {s : Ledger.State n} {id : Nat}
  {u : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent} {left right : List Tagged}
  {vs : List Capture} {env : Present} {client : Request}

/-- Local evidence gate. It consumes an already decoded client request and
the ordered public observations. The returned bytes are the wallet output. -/
def release (env : Present) (client : Request) (enc : Encoding) (protect : Users)
    (s : Ledger.State n) (steps : List (Step p n)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (ps : List Packet) (rows : List Row)
    (order : List (Option Channel)) (bs : List (Batch n)) (vs : List Capture) :=
  (WalletScreen.release enc protect s steps forms secrets idle texts ps rows order).filter fun raw =>
    (ClientIdentity.select ClientIdentity.Source.taira env client).isSome &&
      verify 369 taira (project p) bs vs &&
      trace (events steps) bs vs &&
      audit (events steps) forms secrets idle texts rows (browser (events steps)) raw ps order &&
      audit (events steps) forms secrets idle texts rows vs raw ps order

theorem accepted :
    release env client enc protect s steps forms secrets idle texts ps rows order bs vs = some raw ↔
    WalletScreen.release enc protect s steps forms secrets idle texts ps rows order = some raw ∧
    Canonical env client ∧ verify 369 taira (project p) bs vs = true ∧
    trace (events steps) bs vs = true ∧
    audit (events steps) forms secrets idle texts rows (browser (events steps)) raw ps order = true ∧
    audit (events steps) forms secrets idle texts rows vs raw ps order = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,Option.isSome_iff_exists,
    ClientIdentity.selected,exists_eq_right,and_assoc]

theorem retired (old : client.chain = "809574f5-fee7-5e69-bfcf-52451e42d50f") :
    release env client enc protect s steps forms secrets idle texts ps rows order bs vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r pass
  have canonical := (accepted.mp pass).2.1
  exact (WireNetwork.selected ((ClientIdentity.selected _ _ _).mpr
    ⟨canonical,rfl⟩)).2.2.2.2.1 old

theorem invalid (bad : ¬Canonical env client ∨ verify 369 taira (project p) bs vs = false) :
    release env client enc protect s steps forms secrets idle texts ps rows order bs vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro r pass
  obtain ⟨_,clientOK,checked,_⟩ := accepted.mp pass
  exact bad.elim (· clientOK) fun eq => Bool.false_ne_true (eq.symm.trans checked)

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369
    layout protect strict taira.bytes p s w endStore steps ts bs ps rows)
    (ok : release env client enc protect s steps forms secrets idle texts ps rows order bs vs = some raw)

include ok in
theorem identity :
    client.chain = "fc56984b-2be7-431d-840e-21514d1883f0" ∧
    ClientIdentity.NoOverrides env ∧
    ClientIdentity.readNetwork client = some (RequestSigning.identifier taira) ∧
    ClientIdentity.select ClientIdentity.Source.taira env client = some ClientIdentity.Source.taira ∧
    ClientIdentity.Source.taira.discriminant = 369 := by
  have selected := (ClientIdentity.selected env client _).mpr ⟨(accepted.mp ok).2.1,rfl⟩
  obtain ⟨_,disc,_,chain,_,network,clear⟩ := WireNetwork.selected selected
  exact ⟨chain,clear,network,selected,disc⟩

include history ok in
theorem secured (active : bs ≠ []) :
    WalletBalance.Secured enc 369 layout protect strict taira.bytes p s w endStore steps ts bs ps
      forms secrets idle texts rows raw order ∧
    WalletScreen.Safe p (events steps) forms secrets idle texts rows (joined vs raw ps order) ∧
    WalletScreen.Safe p (events steps) forms secrets idle texts rows
      (joined (browser (events steps)) raw ps order) ∧
    bs.length = vs.length ∧
    ∀ k : Nat, ∀ b, bs[k]? = some b → ∃ cap j req, vs[k]? = some cap ∧
      WireHistory.Matched enc 369 taira p steps b j req cap := by
  obtain ⟨prior,_,verified,_,original,pass⟩ := accepted.mp ok
  exact ⟨WalletBalance.secured history prior active,WirePrivacy.guarded history prior pass,
    WirePrivacy.guarded history prior original,WireList.length verified,fun _ _ hit => WireHistory.each history verified hit⟩

include ok in
theorem provenance {k j : Nat} {cap : Capture} {b : Batch n} {req : CanonicalRequest.Accepted}
    (pos : bs[k]? = some b) (slot : vs[k]? = some cap) (tag : b.tag = some (j,req.val)) :
    ∃ d, SignerTimeline.Event.send j (.browser d) ∈ events steps ∧ WireList.capture d = cap := by
  exact (WireTrace.logged_iff tag).mp (WireTrace.checked (accepted.mp ok).2.2.2.1 pos slot)

include history ok in
theorem debitAt {flag : Bool} (hit : InScope (events steps) idle rows id)
    (account : key.account = owner enc (p.verification id))
    (split : ts = left ++ (flag,e) :: right)
    (prior : Iroha.replay (full left) w.numeric.ledger = .ok u)
    (cost : 0 < debit u key e) :
    flag = true ∧ WalletHistory.Charge enc 369 layout protect strict taira.bytes p s w steps bs ps
      forms secrets raw order left key e u id ∧
    WirePayments.Receipt enc 369 layout taira p s steps bs ps forms secrets raw order vs left key e id ∧
    Protected p id (joined vs raw ps order) ∧ SeedIntervals.Safe (p.secret id) (joined vs raw ps order) := by
  obtain ⟨old,_,verified,_,_,pass⟩ := accepted.mp ok
  obtain ⟨main,charge,receipt⟩ := WirePayments.debitAt history old hit account verified split prior cost
  exact ⟨main,charge,receipt,(WirePrivacy.guarded history old pass).profiles id hit⟩

open Lean in
run_elab do
  for name in #[`WireTaira.accepted,
      `WireTaira.retired,
      `WireTaira.invalid,
      `WireTaira.identity,
      `WireTaira.secured,
      `WireTaira.provenance,
      `WireTaira.debitAt] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WireTaira
