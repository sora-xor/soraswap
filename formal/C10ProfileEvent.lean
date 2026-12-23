/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalEvent
import SoraSwap.ProfileSettlement

/-! A stricter local replay of the native principal trace. The complete
registry is a witness supplied by the server operator. Check both the
actual captured request and the aggregate output against this registry. -/
namespace ProfileEvent
open SoraSwap
open SerialGate (Entry Policy)
open SerialRun (steps receipts)
open SerialTrace (Consecutive)
open PrincipalCheckpoint (Checkpoint)
open SignerTimeline (Population Event)
open MultiSigner (events invocations)
open PostedHistory (Batch)
open CodeC10Privacy (Channel)
open WireList (Capture)
open SigningFiles (Bytes)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open CanonicalRequest (Accepted)
open ProfileGuard (Registry Safe)
open Ledger (Op)
set_option Elab.async false

variable {n : Nat} {p : Population} {cfg : Policy} {registry : Registry}
    {env : SourceBatch.Inputs n} {inputs : PrincipalAudit.Inputs p}
    {start last : Checkpoint n} {pages : List (Entry p n)}
    {order : List (Option Channel)} {raw : Bytes}
    {m : Layout n} {strict : Bool} {w z : Store} {ts pre post : List Tagged}
    {bs : List (Batch n)} {b : Batch n} {op : Op n}
    {k i j : Nat} {cap : Capture} {req : Accepted} {left right : Iroha.Ledger}

def release (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (registry : Registry) (start : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) : Option (Checkpoint n × Bytes) :=
  PrincipalRelease.release ⟨cfg,some registry⟩ env inputs start pages order

theorem accepted : release cfg env inputs registry start pages order = some (last,raw) ↔
    SerialRelease.release cfg start.native pages order = some (last.native,raw) ∧
    (PrincipalRelease.hashes start pages = true ∧
      ProfileOutputs.check (SettlementPrivacy.server (PrincipalRelease.fields cfg pages) registry)
        inputs pages order raw = true) ∧
    ProfileSettlement.advance 369 WireNetwork.taira env inputs (PrincipalRelease.fields cfg pages)
      registry start (steps pages) (receipts pages) = some last :=
  PrincipalRelease.accepted (cfg := ⟨cfg,some registry⟩)

theorem noOutput
    (failed : ProfileOutputs.check (SettlementPrivacy.server (PrincipalRelease.fields cfg pages) registry)
      inputs pages order (SerialSecurity.data pages) = false) :
    release cfg env inputs registry start pages order = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  rintro ⟨finish,reply⟩ ok
  have same := (PrincipalRelease.exactOutput (cfg := ⟨cfg,some registry⟩) ok).1
  have safe := (accepted.mp ok).2.1.2
  rw [same,failed] at safe
  contradiction

structure Audit (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (registry : Registry) (start last : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) (raw : Bytes) : Prop where
  principal : PrincipalEvent.Audit ⟨cfg,some registry⟩ env inputs start last pages order raw
  profiles : ProfileSettlement.Result 369 WireNetwork.taira env inputs (PrincipalRelease.fields cfg pages)
    registry start last (steps pages) (receipts pages)
  streams : ProfileOutputs.Protected (PrincipalRelease.fields cfg pages) registry inputs pages order raw
  reply : ∀ other profile, (other,profile) ∈ registry → Safe cfg.forms profile (.json raw)

theorem checked (pass : release cfg env inputs registry start pages order = some (last,raw))
    (entries : env.model.entries = bundle) (table : env.model.table = CoverPayment.table)
    (functions : env.model.functions = AssetBindings.all)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped bundle (invocations (steps pages))) :
    Audit cfg env inputs registry start last pages order raw := by
  obtain ⟨_,⟨_,outputs⟩,step⟩ := accepted.mp pass
  have result := (ProfileSettlement.verified _root_.checked PrincipalPayment.predictions
    369 WireNetwork.taira env inputs (PrincipalRelease.fields cfg pages) registry
    start last _ _ entries table functions codec mapped step).1
  have streams := ProfileOutputs.protectedStreams result.principal.localChecks outputs
  exact ⟨PrincipalEvent.checked (cfg := ⟨cfg,some registry⟩) pass entries table functions codec mapped,
    result,streams,(ProfileOutputs.reply streams).1.1⟩

structure Evidence (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (registry : Registry) (start last : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) (raw : Bytes) (m : Layout n) (w z : Store)
    (ts : List Tagged) (bs : List (Batch n)) (k i : Nat) (b : Batch n) (op : Op n)
    (pre post : List Tagged) (left right : Iroha.Ledger) (cap : Capture) (j : Nat) (req : Accepted) : Prop where
  booked : PrincipalEvent.Evidence ⟨cfg,some registry⟩ env inputs start last pages order raw m w z ts bs
    k i b op pre post left right cap j req
  streams : ProfileOutputs.Protected (PrincipalRelease.fields cfg pages) registry inputs pages order raw
  sent : ∃ d sig, Event.send j (.browser d) ∈ events (steps pages) ∧
    BrowserSubmission.Bound d sig ∧ d.sent.req = req.val ∧ d.sent.wire.body = cap.body ∧
    ProfileHistory.Protected registry (inputs j) d.sent ∧ SettlementPrivacy.UniqueLogin registry inputs j d
  exchange : ∀ other b, (other,b) ∈ registry →
    Safe (inputs j).codecs b (.json cap.body) ∧ Safe cfg.forms b (.json raw)

theorem protect (audit : Audit cfg env inputs registry start last pages order raw)
    (posted : PrincipalEvent.Evidence ⟨cfg,some registry⟩ env inputs start last pages order raw m w z ts bs
      k i b op pre post left right cap j req) :
    Evidence cfg env inputs registry start last pages order raw m w z ts bs
      k i b op pre post left right cap j req := by
  obtain ⟨t,funded⟩ := posted.ticket
  obtain ⟨front,call,rest,state,loc,_,_,authorized⟩ := funded.authorized
  obtain ⟨sig,d,l,r,order,_,eq,bound,_⟩ := authorized.source
  have seen : Event.send j (.browser d) ∈ events (steps pages) := by
    rw [loc,events,List.filterMap_append]
    exact List.mem_append_left _ (show Event.send j (.browser d) ∈ events front by rw [order]; simp)
  have body : d.sent.wire.body = cap.body := by
    rw [← funded.signatures.body,funded.exact,eq]; rfl
  refine ⟨posted,audit.streams,⟨d,sig,seen,bound,eq.symm,body,
    ProfileHistory.browser audit.profiles.profiles seen,
    SettlementPrivacy.uniqueLogin audit.profiles.principal.localChecks seen⟩,?_⟩
  rw [← body]
  exact fun _ _ mem => ⟨ProfileHistory.sent_bytes audit.profiles.profiles seen mem,audit.reply _ _ mem⟩

theorem atOperation (audit : Audit cfg env inputs registry start last pages order raw)
    (trace : Consecutive cfg m strict p start.native.balances w z pages ts bs)
    (slot : bs[k]? = some b) (hit : b.ops[i]? = some op) :
    ∃ pre post left right cap j req,
      Evidence cfg env inputs registry start last pages order raw m w z ts bs
        k i b op pre post left right cap j req := by
  obtain ⟨pre,post,left,right,cap,j,req,evidence⟩ := PrincipalEvent.atOperation audit.principal trace slot hit
  exact ⟨pre,post,left,right,cap,j,req,protect audit evidence⟩

theorem atEvent (audit : Audit cfg env inputs registry start last pages order raw)
    (trace : Consecutive cfg m strict p start.native.balances w z pages ts bs)
    {e : Iroha.LedgerEvent} (physical : ts = pre ++ (true,e) :: post) :
    ∃ k i b op left right cap j req, m.event op = e ∧
      Evidence cfg env inputs registry start last pages order raw m w z ts bs
        k i b op pre post left right cap j req := by
  obtain ⟨k,i,b,op,left,right,cap,j,req,eq,evidence⟩ := PrincipalEvent.atEvent audit.principal trace physical
  exact ⟨k,i,b,op,left,right,cap,j,req,eq,protect audit evidence⟩

/-- An offline caller can distinguish an empty approved response from
failure. No failure branch returns a candidate checkpoint or reply. -/
def applyReview (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (registry : Registry) (start : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) :=
  match release cfg env inputs registry start pages order with
  | none => (start,none)
  | some (next,reply) => (next,some reply)

theorem applied :
    applyReview cfg env inputs registry start pages order = (last,some raw) ↔
    release cfg env inputs registry start pages order = some (last,raw) := by
  unfold applyReview
  cases release cfg env inputs registry start pages order with
  | none => simp
  | some pair => cases pair; simp

theorem retained :
    applyReview cfg env inputs registry start pages order = (last,none) ↔
    last = start ∧ release cfg env inputs registry start pages order = none := by
  unfold applyReview
  cases release cfg env inputs registry start pages order with
  | none => simp [eq_comm]
  | some pair => cases pair; simp

-- Privacy of a released observation follows from the checks themselves.
-- No trace, contract mapping or source validity hypothesis is needed.
def observations (inputs : PrincipalAudit.Inputs p) (pages : List (Entry p n))
    (order : List (Option Channel)) :=
  ProfileExposure.sequences (ProfileExposure.requests inputs (events (steps pages)))
    (ProfileOutputs.streams pages order (SerialSecurity.data pages))

theorem withheld
    (failed : SettlementPrivacy.accept
        (SettlementPrivacy.server (PrincipalRelease.fields cfg pages) registry)
        inputs (events (steps pages)) = true →
      ¬ ProfileOutputs.Protected (PrincipalRelease.fields cfg pages) registry inputs pages order
        (SerialSecurity.data pages)) :
    applyReview cfg env inputs registry start pages order = (start,none) := by
  apply retained.mpr
  refine ⟨rfl,Option.eq_none_iff_forall_not_mem.mpr ?_⟩
  rintro ⟨finish,reply⟩ pass
  obtain ⟨_,⟨_,streams⟩,settle⟩ := accepted.mp pass
  have auth := (PrincipalSettlement.accepted.mp (ProfileSettlement.accepted.mp settle).1).2.1
  have same := (PrincipalRelease.exactOutput (cfg := ⟨cfg,some registry⟩) pass).1
  rw [same] at streams
  exact failed auth (ProfileOutputs.protectedStreams auth streams)

variable {block layer part view : Bytes} {key : SigningBoundary.Seed}

theorem confidential {text word : String}
    (selected : text ∈ (PrincipalRelease.fields cfg pages).confidential)
    (form : PrincipalPrivacy.Form (PrincipalRelease.fields cfg pages) text word)
    (nonempty : word ≠ "") (visible : block ∈ observations inputs pages order)
    (decoded : layer ∈ ProfileGuard.layers (.json block))
    (inside : List.IsInfix part layer) (read : CurlRelease.Reading part view)
    (leak : List.IsInfix (ClientEcho.utf8 word) view) :
    applyReview cfg env inputs registry start pages order = (start,none) := by
  apply withheld
  intro _ safe
  exact ((safe _ visible).2 _ decoded _ inside _ read).2 _ selected _ nonempty form leak

def coveredKey (cfg : Policy) (registry : Registry) (pages : List (Entry p n))
    (key : SigningBoundary.Seed) :=
  (∃ i, (CredentialBinding.Uses (events (steps pages)) i ∨
      i ∈ (PrincipalRelease.fields cfg pages).idle) ∧ p.secret i = key) ∨
  ∃ name binding s, (name,binding) ∈ registry ∧ binding.secret = some s ∧ SignerWire.Bound s key

theorem exposedKey (enrolled : coveredKey cfg registry pages key)
    (visible : block ∈ observations inputs pages order)
    (decoded : layer ∈ ProfileGuard.layers (.json block))
    (inside : List.IsInfix part layer) (read : CurlRelease.Reading part view)
    (leak : ¬ PrincipalPrivacy.Hidden key view) :
    applyReview cfg env inputs registry start pages order = (start,none) := by
  apply withheld
  intro _ safe
  apply leak
  rcases enrolled with ⟨i,used,rfl⟩ | ⟨name,binding,s,member,signer,bound⟩
  · exact ((safe _ visible).2 _ decoded _ inside _ read).1 _ used
  · exact (((safe _ visible).1 _ _ member).1 _ signer).2 _ bound _ decoded _ inside _ read

theorem rawSeed (enrolled : coveredKey cfg registry pages key)
    (visible : block ∈ observations inputs pages order) (leak : List.IsInfix key.val block) :
    applyReview cfg env inputs registry start pages order = (start,none) :=
  exposedKey enrolled visible List.mem_cons_self (List.infix_refl block) .literal
    (fun hidden => hidden.1.1 leak)

theorem privateKey {event : Event p}
    (used : CredentialBinding.Uses (events (steps pages)) i ∨
      i ∈ (PrincipalRelease.fields cfg pages).idle)
    (seen : event ∈ events (steps pages)) (basic : PrincipalPrivacy.basic inputs event = some raw)
    (inside : List.IsInfix part raw) (read : CurlRelease.Reading part view)
    (leak : ¬ PrincipalPrivacy.Hidden (p.secret i) view) :
    applyReview cfg env inputs registry start pages order = (start,none) := by
  apply withheld
  intro auth _
  exact leak (SettlementPrivacy.privateKeys auth seen basic _ inside _ read _ used)

theorem collision {name user password : String} {binding : SignerAccess.Binding} {block : Bytes}
    (member : (name,binding) ∈ registry) (login : binding.basic = some (user,password))
    (present : password ≠ "")
    (visible : block ∈ ProfileExposure.sequences
      (ProfileExposure.requests inputs (events (steps pages)))
      (ProfileOutputs.streams pages order (SerialSecurity.data pages)))
    (leak : List.IsInfix (ClientEcho.utf8 password) block) :
    applyReview cfg env inputs registry start pages order = (start,none) :=
  retained.mpr ⟨rfl,noOutput (ProfileOutputs.refused member login present visible leak)⟩

open Lean in
run_elab do
  for name in #[`ProfileEvent.accepted,
      `ProfileEvent.noOutput,
      `ProfileEvent.checked,
      `ProfileEvent.protect,
      `ProfileEvent.atOperation,
      `ProfileEvent.atEvent,
      `ProfileEvent.applied,
      `ProfileEvent.retained,
      `ProfileEvent.withheld,
      `ProfileEvent.confidential,
      `ProfileEvent.exposedKey,
      `ProfileEvent.rawSeed,
      `ProfileEvent.privateKey,
      `ProfileEvent.collision] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end ProfileEvent
