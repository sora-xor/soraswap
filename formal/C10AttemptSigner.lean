/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptGate

namespace AttemptSigner
open SoraSwap
open Ledger (State Op)
open MultiSigner (Step ledger events)
open SignerTimeline (Population Event)
open PostedHistory (Batch)
open CanonicalRequest (Accepted)
open WireList (Capture capture)
open RequestSigning.Projection (Network)
open AttemptRollback (trim preserved)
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
open AttemptGate (release)
open NativeC10HistoryApproval (Signer)
open NativeC10Batch (Paid)
open WireHistory (Matched)
open WireCertificate (Bound)
set_option Elab.async false

variable {n : Nat} {p : Population} {s t : State n} {xs ys : List (Step p n)}
  {prior : List (Event p)} {b : Batch n} {j i k : Nat} {req : Accepted} {cap : Capture}
  {vs : List Capture} {chain : UInt16} {net : Network} {enc : Encoding} {m : Layout n}
  {protect : Users} {strict : Bool} {w v : Store} {ts : List Tagged} {bs : List (Batch n)}
  {ps : List Packet} {rows : List Row} {raw : Bytes} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)} {env : Present}
  {client : ClientIdentity.Request} {op : Op n} {l : Iroha.Ledger}

theorem paid (same : events xs = events ys) (paid : Paid chain p ys b j req) :
    Paid chain p xs b j req := by
  refine ⟨paid.tag,?_,paid.authority⟩
  rw [same]
  exact paid.evidence

theorem restore (prior : Signer chain p s (trim s xs) ps forms secrets b j req) :
    Signer chain p s xs ps forms secrets b j req := by
  have log := (preserved s xs).visible
  refine ⟨paid log prior.paid,?_,log.symm ▸ prior.used,prior.profile,?_,prior.included,prior.output⟩
  · obtain ⟨front,call,rest,last,loc,eq,tag,ran,_,direct,reuse⟩ := prior.before
    obtain ⟨before,after,t,split,trimmed,done,active,tail⟩ := AttemptLift.occurrence loc
    have state := (preserved s before).balances.trans (congrArg (ledger s) trimmed)
    rw [← state,done] at ran
    have same := Option.some.inj ran
    subst last
    refine ⟨before,call,after,t,split,eq,tag,done,active,?_,?_⟩
    · unfold SharedSeries.Direct
      rw [(preserved s before).visible,trimmed]
      exact direct
    · unfold EdHistory.NoReuse
      rw [(preserved t after).orders,tail]
      exact reuse
  · rw [log]
    exact prior.hidden

theorem matched (same : events xs = events ys)
    (valid : Matched enc chain net p ys b j req cap) :
    Matched enc chain net p xs b j req cap := by
  refine ⟨valid.record,paid same valid.payer,valid.body,valid.network,valid.selected,
    valid.identified,valid.key,valid.target,valid.checked,?_⟩
  rw [same]
  exact valid.event

theorem verifyDelivery {d : BrowserSubmission.Delivery (p.context j)}
    (auth : p.verification j = EdPublic.derive (p.secret j))
    (valid : Matched enc chain net p xs b j req cap)
    (eq : req.val = d.sent.req) (same : capture d = cap) :
    ∃ sig, WireOrigin.Sent chain net p j req d sig := by
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted d
  have proofInput := valid.checked
  rw [← same,eq] at proofInput
  have body : (p.context j).fields d.sent.req.body = BodyCodec.decode d.sent.req.body :=
    congrFun valid.record.codec _
  have correct : EdDelivery.Correct (EdDelivery.project d.sent) := by
    rw [EdDelivery.project,body]
    exact proofInput
  have proof := EdDelivery.bound (CredentialBinding.confirmed auth bound.evidence) correct
  exact ⟨sig,WireOrigin.observed valid.record.codec valid.record.networkBytes
    valid.record.account eq bound proof⟩

variable (history : Linked compiled registryCodes bundle targetCalls signingBytes enc 369 m
    protect strict taira.bytes p s w v (trim s xs) ts bs ps rows)
    (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw)

include history ok in
theorem bound
    (prior : Bound enc m protect p s (trim s xs) bs ps forms secrets raw order vs k i b op l cap j req)
    (slot : bs[k]? = some b) (atOp : b.ops[i]? = some op) :
    Bound enc m protect p s xs bs ps forms secrets raw order vs k i b op l cap j req := by
  have same := (preserved s xs).visible
  have original := restore prior.signer
  have old := (WireTaira.accepted.mp (AttemptGate.core history ok)).1
  have once := WireOrder.checked history old
  refine ⟨prior.receipt,matched same prior.matched,?_,original,
    WireAdmission.admitted (AttemptGate.orderEq history) once slot atOp original,prior.payer,?_⟩
  · rw [same]
    exact prior.logged
  · rw [same]
    exact prior.privateOutputs

open Lean in
run_elab do
  for name in #[`AttemptSigner.paid,
      `AttemptSigner.restore,
      `AttemptSigner.matched,
      `AttemptSigner.verifyDelivery,
      `AttemptSigner.bound] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptSigner
