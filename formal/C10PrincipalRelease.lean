/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalPayment
import C10ProfileOutputs
import C10SerialOperation

/-! Check the entire response before releasing any bytes or changing the
checkpoint. Use one selection for the recorded sends and the native rows. -/
namespace PrincipalRelease
open SoraSwap
open SerialGate (Entry)
open SerialRun (steps receipts)
open PrincipalCheckpoint (Checkpoint)
open SignerTimeline (Population)
open MultiSigner (events invocations)
open PostedHistory (posted)
open CodeC10Privacy (Channel)
open WireNetwork (taira)
open SigningFiles (Bytes)
set_option Elab.async false

structure Policy extends SerialGate.Policy where
  registry : Option ProfileGuard.Registry

variable {n : Nat} {p : Population} {cfg : Policy}
    {env : SourceBatch.Inputs n} {inputs : PrincipalAudit.Inputs p}
    {start last : Checkpoint n} {pages : List (Entry p n)}
    {order : List (Option Channel)} {raw : Bytes}

def fields (cfg : SerialGate.Policy) (pages : List (Entry p n)) : PrincipalPrivacy.Selection :=
  let rows := pages.flatMap Entry.rows
  ⟨EdPublic.derive,cfg.forms,cfg.secrets,
    pages.flatMap Entry.idle ++ rows.flatMap fun row => row.policy.idle,
    pages.flatMap Entry.texts ++ rows.flatMap fun row => row.policy.texts⟩

def selection (cfg : Policy) (pages : List (Entry p n)) : SettlementPrivacy.Policy :=
  ⟨fields cfg.toPolicy pages,cfg.registry⟩

def review (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (start : Checkpoint n) (pages : List (Entry p n)) :=
  let xs := steps pages
  decide (env.network = taira.bytes) &&
    SettlementPrivacy.accept (selection cfg pages) inputs (events xs) &&
    SharedSafety.accept env.users start.native.balances xs (SourceBatch.predict env) &&
    (events xs).all (PrincipalAudit.clean inputs)

def aligned (p : Population) (b : PostedHistory.Batch n) :=
  b.tag.any fun (k,q) => decide (q.body.length < 2^61 ∧ p.sha k q.body = BodyHash.digest q.body)

def hashes (start : Checkpoint n) (pages : List (Entry p n)) :=
  (posted start.native.balances (steps pages)).all (aligned p) &&
    (receipts pages).all fun cap => decide (cap.frame.payload.length < 2^128)

def release (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (start : Checkpoint n) (pages : List (Entry p n)) (order : List (Option Channel)) :
    Option (Checkpoint n × Bytes) := do
  let (next,reply) ← SerialRelease.release cfg.toPolicy start.native pages order
  if review cfg env inputs start pages && (hashes start pages &&
      ProfileOutputs.check (selection cfg pages) inputs pages order reply) then
    let unused ← PrincipalLimits.run p.verification start.tickets
      (posted start.native.balances (steps pages))
    return (⟨next,unused⟩,reply)
  else none

theorem accepted : release cfg env inputs start pages order = some (last,raw) ↔
    SerialRelease.release cfg.toPolicy start.native pages order = some (last.native,raw) ∧
    (hashes start pages = true ∧ ProfileOutputs.check (selection cfg pages) inputs pages order raw = true) ∧
    PrincipalSettlement.advance 369 taira env inputs (selection cfg pages)
      start (steps pages) (receipts pages) = some last := by
  have eq : PrincipalSettlement.advance 369 taira env inputs (selection cfg pages)
      start (steps pages) (receipts pages) =
      if review cfg env inputs start pages then
        PrincipalCheckpoint.advance 369 taira start (steps pages) (receipts pages)
      else none := rfl
  rw [eq,release]
  cases hit : SerialRelease.release cfg.toPolicy start.native pages order with
  | none => simp
  | some pair =>
    obtain ⟨next,reply⟩ := pair
    have native := SerialRelease.journal hit
    cases last
    cases review cfg env inputs start pages <;> cases hashes start pages <;>
      simp [PrincipalCheckpoint.advance,native,Option.bind_eq_some_iff,Prod.mk.injEq,
        and_left_comm,and_comm]
    intro same _ _
    rw [same]

theorem exactOutput (pass : release cfg env inputs start pages order = some (last,raw)) :
    raw = SerialSecurity.data pages ∧ SerialSecurity.Screened cfg.toPolicy pages raw := by
  obtain ⟨eq,safe⟩ := SerialSecurity.across (accepted.mp pass).1 (front := pages)
    (rest := []) (List.append_nil _).symm
  have same : raw = SerialSecurity.data pages := by simpa [SerialSecurity.data] using eq
  exact ⟨same,eq.symm ▸ safe⟩

theorem verified (pass : release cfg env inputs start pages order = some (last,raw))
    (entries : env.model.entries = bundle) (table : env.model.table = CoverPayment.table)
    (functions : env.model.functions = AssetBindings.all)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped bundle (invocations (steps pages))) :
    PrincipalSettlement.Result 369 taira env inputs (selection cfg pages) start last
      (steps pages) (receipts pages) := by
  exact (PrincipalSettlement.verified checked PrincipalPayment.predictions
    369 taira env inputs (selection cfg pages) start last _ _ entries table functions
    codec mapped (accepted.mp pass).2.2).1

theorem stale {v : WireList.Capture} (seen : v ∈ receipts pages)
    (old : TransactionOnce.stamp PayloadHash.digest v ∈ start.native.used) :
    release cfg env inputs start pages order = none := by
  rw [release,SerialRelease.stale seen old]
  rfl

theorem noTicket {b : PostedHistory.Batch n}
    (hit : b ∈ posted start.native.balances (steps pages))
    (missing : ∀ t ∈ start.tickets,
      SharedCheck.request p.verification b ≠ some (PrincipalLimits.identity t)) :
    release cfg env inputs start pages order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨finish,reply⟩ ok
  have paid := (PrincipalSettlement.accepted.mp (accepted.mp ok).2.2).2.2.2
  rw [PrincipalCheckpoint.missing hit missing] at paid
  contradiction


structure Signed (p : Population) (j : Nat) (q : CanonicalRequest.Request)
    (v : WireList.Capture) : Prop where
  body : q.body = v.body
  sha : BodyHash.Conforms v.body (p.sha j v.body)
  payload : PayloadHash.Conforms v.frame.payload (PayloadHash.digest v.frame.payload)
  native : ∃ sig, BodyCodec.decode v.body "signature_b64" = some sig ∧
    EdDelivery.Evidence (p.verification j) (PayloadHash.signing v.frame.payload) sig
  http : EdDelivery.Evidence (p.verification j) (CanonicalRequest.signed BodyHash.digest q)
    v.frame.headers.signature

theorem signed (ok : release cfg env inputs start pages order = some (last,raw))
    {k j : Nat} {b : PostedHistory.Batch n} {q : CanonicalRequest.Request} {v : WireList.Capture}
    (slot : (posted start.native.balances (steps pages))[k]? = some b)
    (tag : b.tag = some (j,q)) (capture : (receipts pages)[k]? = some v) :
    Signed p j q v := by
  obtain ⟨passed,⟨checked,_⟩,_⟩ := accepted.mp ok
  obtain ⟨bodies,frames⟩ := Bool.and_eq_true_iff.mp checked
  have valid := List.all_eq_true.mp bodies b (List.mem_of_getElem? slot)
  simp only [aligned,tag,Option.any_some,decide_eq_true_eq] at valid
  have size := of_decide_eq_true (List.all_eq_true.mp frames v (List.mem_of_getElem? capture))
  have journal := (TransactionJournal.accepted.mp (SerialRelease.journal passed)).2
  obtain ⟨other,i,r,sig,atSlot,mark,body,_,header,inner,outer⟩ :=
    TransactionReceipt.verified journal capture
  cases Option.some.inj (atSlot.symm.trans slot)
  cases Option.some.inj (mark.symm.trans tag)
  refine ⟨body,?_,(PayloadHash.exact ..).mpr ⟨size,rfl⟩,⟨sig,?_,inner⟩,?_⟩
  · rw [← body]
    exact (BodyHash.exact ..).mpr ⟨valid.1,valid.2.symm⟩
  · rw [← body]
    exact header
  · rw [CanonicalRequest.signed,← valid.2]
    exact outer

-- These checks use the synthetic cover request, independent of Taira admission.
#guard aligned CoverPayment.users (PostedHistory.batch (CoverPayment.invoke CoverPayment.authorize))
#guard !aligned {CoverPayment.users with sha := fun _ _ => []}
  (PostedHistory.batch (CoverPayment.invoke CoverPayment.authorize))

open Lean in
run_elab do
  for name in #[`PrincipalRelease.accepted,
      `PrincipalRelease.exactOutput,
      `PrincipalRelease.verified,
      `PrincipalRelease.stale,
      `PrincipalRelease.noTicket,
      `PrincipalRelease.signed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end PrincipalRelease
