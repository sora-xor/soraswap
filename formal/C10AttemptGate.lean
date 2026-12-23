/- SPDX-License-Identifier: Apache-2.0 -/
import C10EarlierValid
import SoraSwap.AttemptPrivacy
import SoraSwap.AttemptLift

namespace AttemptGate
open SoraSwap
open Ledger (State Op)
open MultiSigner (Call Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch batch posted)
open CanonicalRequest (Accepted)
open WireList (Capture capture project verify)
open AttemptRollback (Same trim)
open NativeC10WriterHistory (Linked)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
open ClientIdentity (Present)
open WireTrace (browser)
open WirePrivacy (joined)
open FirstRejection (At)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs ys left right : List (Step p n)}
  {prior : List (Event p)} {c : Call n} {j i : Nat} {req : Accepted} {cap : Capture}
  {vs : List Capture} {enc : Encoding} {m : Layout n} {protect : Users} {strict : Bool}
  {w v : Store} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {raw : Bytes} {forms : Codecs} {secrets : Credentials} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)} {env : Present}
  {client : ClientIdentity.Request} {op : Op n} {u : State n}

/-- Use the actual posted list computed from the supplied attempts.
Return only the original wallet bytes. The failure report stays private. -/
def release (env : Present) (client : ClientIdentity.Request) (enc : Encoding) (protect : Users)
    (s : State n) (xs : List (Step p n)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (ps : List Packet) (rows : List Row)
    (order : List (Option Channel)) (vs : List Capture) :=
  (WireTaira.release env client enc protect s xs forms secrets idle texts ps rows order
    (posted s xs) vs).filter fun _ => EarlierSend.check s xs vs &&
      NativeC10User.localCheck (events xs)

theorem accepted : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw ↔
    WireTaira.release env client enc protect s xs forms secrets idle texts ps rows order
      (posted s xs) vs = some raw ∧ EarlierSend.check s xs vs = true ∧
      NativeC10User.localCheck (events xs) = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true]

theorem exposed (bad : (∃ j, Event.exposeKey j ∈ events xs) ∨
    (∃ id, Event.exposePassword id ∈ events xs) ∨
    (∃ j, CredentialBinding.Uses (events xs) j ∧ p.verification j ≠ EdPublic.derive (p.secret j))) :
    release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out pass
  exact Bool.false_ne_true ((CredentialBinding.failure.mpr bad).symm.trans (accepted.mp pass).2.2)

theorem congruent (eq : Same s xs ys) :
    release env client enc protect s xs forms secrets idle texts ps rows order vs =
      release env client enc protect s ys forms secrets idle texts ps rows order vs := by
  have publicCheck := AttemptPrivacy.same eq.visible eq.orders
  unfold release WireTaira.release WalletScreen.release WriterCredentials.release
    NativeC10History.verify NativeC10Fresh.verify
  rw [publicCheck,eq.visible,eq.orders,EarlierSend.congruent eq]

theorem failed (reject : At c.inv.auth (ledger s left) c.inv.ops i op u) :
    release env client enc protect s (left ++ .invoke c :: right) forms secrets idle texts ps rows order vs =
      release env client enc protect s (left ++ right) forms secrets idle texts ps rows order vs := by
  exact congruent (AttemptRollback.failed reject)

theorem normalized :
    release env client enc protect s xs forms secrets idle texts ps rows order vs =
      release env client enc protect s (trim s xs) forms secrets idle texts ps rows order vs := by
  exact congruent (AttemptRollback.preserved s xs)

theorem missing (wrong : (posted s xs).length ≠ vs.length) : release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out pass
  exact wrong (WireList.length (WireTaira.accepted.mp (accepted.mp pass).1).2.2.1)

theorem late (split : xs = left ++ .invoke c :: right)
    (ran : Ledger.run c.inv.auth (ledger s left) c.inv.ops = some t)
    (active : c.inv.ops ≠ []) (tag : (batch c).tag = some (j,req.val))
    (slot : vs[(posted s left).length]? = some cap)
    (absent : ∀ d, Event.send j (.browser d) ∈ events left → req.val = d.sent.req → capture d ≠ cap) :
    release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  rw [release,EarlierSend.earlierOnly split ran active tag slot absent]
  simp

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369 m
    protect strict taira.bytes p s w v (trim s xs) ts bs ps rows)
    (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)

include history in
theorem orderEq : posted s xs = bs := by
  have path := NativeC10Series.replayed (NativeC10History.series (NativeC10WriterHistory.paired history).1)
  exact (AttemptRollback.preserved s xs).orders.trans path.order

include history in
theorem complete :
    ∃ vs, verify 369 taira (project p) (posted s xs) vs = true ∧ EarlierSend.check s xs vs = true := by
  rw [orderEq history]
  obtain ⟨captures,valid,early⟩ := EarlierValid.complete history []
  exact ⟨captures,valid,(EarlierSend.congruent (AttemptRollback.preserved s xs)).trans early⟩

include history ok in
theorem core :
    WireTaira.release env client enc protect s (trim s xs) forms secrets idle texts ps rows order bs vs =
      some raw := by
  rw [normalized] at ok
  have prior := (accepted.mp ok).1
  rw [← (AttemptRollback.preserved s xs).orders,orderEq history] at prior
  exact prior

include history ok in
theorem safe :
    WalletScreen.Safe p (events xs) forms secrets idle texts rows (joined (browser (events xs)) raw ps order) ∧
    WalletScreen.Safe p (events xs) forms secrets idle texts rows (joined vs raw ps order) ∧
    ∀ out ∈ WriterCredentials.outputs raw ps order, WalletScreen.Safe p (events xs) forms secrets idle texts rows out := by
  obtain ⟨prior,_,_,_,sent,receipts⟩ := WireTaira.accepted.mp (core history ok)
  rw [(AttemptRollback.preserved s xs).visible]
  exact ⟨WirePrivacy.guarded history prior sent,WirePrivacy.guarded history prior receipts,
    fun _ hit => WalletScreen.guarded history prior hit⟩

open Lean in
run_elab do
  for name in #[`AttemptGate.accepted,
      `AttemptGate.exposed,
      `AttemptGate.congruent,
      `AttemptGate.failed,
      `AttemptGate.normalized,
      `AttemptGate.missing,
      `AttemptGate.late,
      `AttemptGate.orderEq,
      `AttemptGate.complete,
      `AttemptGate.core,
      `AttemptGate.safe] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptGate
