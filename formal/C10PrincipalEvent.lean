/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalRelease

/-! Attribute every tagged native principal event to its actual ticket,
including multiple operations in one signed request. Auxiliary handler
events are outside the principal limits. -/
namespace PrincipalEvent
open SoraSwap
open SerialGate (Entry)
open SerialRun (steps receipts)
open SerialTrace (Consecutive)
open PrincipalRelease (Policy selection release)
open PrincipalCheckpoint (Checkpoint Payment)
open PrincipalLimits (Ticket cost limit charge)
open SignerTimeline (Population Event)
open MultiSigner (events invocations)
open PostedHistory (Batch batch posted)
open CodeC10Privacy (Channel)
open WireNetwork (taira)
open WireList (Capture)
open SigningFiles (Bytes)
open NativeProgram (Store)
open NativePosting (Tagged)
open NativeScale (Layout)
open NativeOwnerRules (owner)
open CanonicalRequest (Accepted)
open Ledger (Op)
set_option Elab.async false

variable {n : Nat} {p : Population} {cfg : Policy}
    {env : SourceBatch.Inputs n} {inputs : PrincipalAudit.Inputs p}
    {start last : Checkpoint n} {pages : List (Entry p n)}
    {order : List (Option Channel)} {raw : Bytes}
    {m : Layout n} {strict : Bool} {w z : Store} {ts pre post : List Tagged}
    {bs : List (Batch n)} {b : Batch n} {op : Op n}
    {k i j : Nat} {cap : Capture} {req : Accepted} {left right : Iroha.Ledger}

structure Audit (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (start last : Checkpoint n) (pages : List (Entry p n))
    (order : List (Option Channel)) (raw : Bytes) : Prop where
  ok : release cfg env inputs start pages order = some (last,raw)
  result : PrincipalSettlement.Result 369 taira env inputs (selection cfg pages) start last
    (steps pages) (receipts pages)

theorem checked (pass : release cfg env inputs start pages order = some (last,raw))
    (entries : env.model.entries = bundle) (table : env.model.table = CoverPayment.table)
    (functions : env.model.functions = AssetBindings.all)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (mapped : AssetTrace.Mapped bundle (invocations (steps pages))) :
    Audit cfg env inputs start last pages order raw :=
  ⟨pass,PrincipalRelease.verified pass entries table functions codec mapped⟩

theorem component (hit : b.ops[i]? = some op) (u : PrincipalLimits.Bucket n) :
    charge u op ≤ cost u b.ops := by
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem (List.mem_of_getElem? hit)
  simp only [cost,eq,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
  omega

structure Funded (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (start last : Checkpoint n) (pages : List (Entry p n)) (m : Layout n)
    (k : Nat) (b : Batch n) (op : Op n) (left : Iroha.Ledger) (cap : Capture)
    (j : Nat) (req : Accepted) (t : Ticket n) : Prop where
  payment : Payment 369 taira p start last (receipts pages) k b j cap t
  exact : t.request = req.val
  signatures : PrincipalRelease.Signed p j t.request cap
  source : ∃ ticket rule, SourceValidity.Result env j req.val b.ops ticket rule ∧
    SourceAudit.calculate env (j,req.val) = some b
  authorized : ∃ front call rest s, steps pages = front ++ .invoke call :: rest ∧
    b = batch call ∧ k = (posted start.native.balances front).length ∧
    PrincipalAudit.Receipt (steps pages) front rest call start.native.balances s j req
      (SourceBatch.predict env) inputs start.tickets last.tickets
  privateBody : PrincipalPrivacy.Protected (selection cfg pages).toSelection (events (steps pages)) cap.body
  limits : ∀ u, charge u op ≤ cost u b.ops ∧ cost u b.ops ≤ limit t u
  wallets : ∀ account, Native.debit left (m.key op.asset account) (m.event op) ≤
    limit t (op.asset,.debit account)
  principal : ∀ key, 0 < Native.debit left key (m.event op) → cfg.protect key.account = true →
    key.account = owner cfg.enc t.key

theorem fund (audit : Audit cfg env inputs start last pages order raw)
    (record : WireOperations.Posted m start.native.balances last.native.balances w z ts bs
      k i b op pre post left right)
    (signed : WireCertificate.Bound cfg.enc m cfg.protect p start.native.balances
      (steps pages) bs (pages.flatMap Entry.packets) cfg.forms cfg.secrets raw order
      (receipts pages) k i b op left cap j req)
    (witness : AttemptOperation.Witness start.native.balances (steps pages) bs k i b op cap j req) :
    ∃ t, Funded cfg env inputs start last pages m k b op left cap j req t := by
  obtain ⟨front,call,rest,s,d,sig,loc,rfl,tag,rfl,_,_,_,ran,_⟩ := witness
  have active : call.inv.ops ≠ [] := by
    have hit := record.operation
    intro empty
    simp [batch,empty] at hit
  obtain ⟨who,q,ticket,rule,v,t,delivery,proof,h,valid,made,paid,exactReq,_,_,privacy,_⟩ :=
    audit.result.calls front call rest s loc ran active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (tag.symm.trans h.tagged))
  have same := Option.some.inj (paid.capture.symm.trans signed.receipt)
  subst v
  have slot := PostedHistory.occurrence loc ran active
  have check := PrincipalRelease.signed audit.ok (b := batch call) (by
    rw [slot,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl) paid.tag signed.receipt
  refine ⟨t,paid,exactReq,check,⟨ticket,rule,valid,made⟩,⟨front,call,rest,s,loc,rfl,rfl,h⟩,privacy,
    fun u => ⟨component record.operation u,paid.covered u⟩,?_,?_⟩
  · intro account
    rw [(record.effect.mapped account).1]
    have bound := Nat.le_trans (component record.operation (op.asset,.debit account))
      (paid.covered (op.asset,.debit account))
    simpa [charge,PrincipalLimits.metric] using bound
  intro key amount guard
  rw [paid.signer]
  exact signed.payer key amount guard

structure Evidence (cfg : Policy) (env : SourceBatch.Inputs n) (inputs : PrincipalAudit.Inputs p)
    (start last : Checkpoint n) (pages : List (Entry p n)) (order : List (Option Channel))
    (raw : Bytes) (m : Layout n) (w z : Store) (ts : List Tagged) (bs : List (Batch n))
    (k i : Nat) (b : Batch n) (op : Op n) (pre post : List Tagged)
    (left right : Iroha.Ledger) (cap : Capture) (j : Nat) (req : Accepted) : Prop where
  posted : WireOperations.Posted m start.native.balances last.native.balances w z ts bs
    k i b op pre post left right
  bound : WireCertificate.Bound cfg.enc m cfg.protect p start.native.balances
    (steps pages) bs (pages.flatMap Entry.packets) cfg.forms cfg.secrets raw order
    (receipts pages) k i b op left cap j req
  call : AttemptOperation.Witness start.native.balances (steps pages) bs k i b op cap j req
  stamp : SerialOperation.Reserved start.native last.native p pages k j cap
  ticket : ∃ t, Funded cfg env inputs start last pages m k b op left cap j req t

theorem atOperation (audit : Audit cfg env inputs start last pages order raw)
    (trace : Consecutive cfg.toPolicy m strict p start.native.balances w z pages ts bs)
    (slot : bs[k]? = some b) (hit : b.ops[i]? = some op) :
    ∃ pre post left right cap j req,
      Evidence cfg env inputs start last pages order raw m w z ts bs
        k i b op pre post left right cap j req := by
  obtain ⟨pre,post,left,right,cap,j,req,record,signed,call,reserved⟩ :=
    SerialOperation.atOperation trace (PrincipalRelease.accepted.mp audit.ok).1 slot hit
  exact ⟨pre,post,left,right,cap,j,req,record,signed,call,reserved,fund audit record signed call⟩

theorem atEvent (audit : Audit cfg env inputs start last pages order raw)
    (trace : Consecutive cfg.toPolicy m strict p start.native.balances w z pages ts bs)
    {e : Iroha.LedgerEvent} (physical : ts = pre ++ (true,e) :: post) :
    ∃ k i b op left right cap j req, m.event op = e ∧
      Evidence cfg env inputs start last pages order raw m w z ts bs
        k i b op pre post left right cap j req := by
  obtain ⟨k,i,b,op,left,right,cap,j,req,eq,record,signed,call,reserved⟩ :=
    SerialOperation.atEvent trace (PrincipalRelease.accepted.mp audit.ok).1 physical
  exact ⟨k,i,b,op,left,right,cap,j,req,eq,record,signed,call,reserved,fund audit record signed call⟩

/-- Check both sides of the exchange for every active or enrolled user,
including a user listed on another native row. -/
theorem exchange (audit : Audit cfg env inputs start last pages order raw)
    (trace : Consecutive cfg.toPolicy m strict p start.native.balances w z pages ts bs)
    (user : WalletRegistry.InScope (events (steps pages)) (pages.flatMap Entry.idle)
      (pages.flatMap Entry.rows) j) {part : Bytes} (slice : List.IsInfix part raw) :
    WriterCredentials.Protected p j part ∧ SeedIntervals.Safe (p.secret j) part ∧
    ∀ e ∈ events (steps pages), ∀ b ∈ PrincipalPrivacy.outputs inputs e, ∀ fragment,
      List.IsInfix fragment b → ∀ view, CurlRelease.Reading fragment view →
      PrincipalPrivacy.Hidden (p.secret j) view := by
  obtain ⟨out,seed⟩ := SerialSecurity.shared (PrincipalRelease.accepted.mp audit.ok).1 trace user slice
  refine ⟨out,seed,?_⟩
  intro e seen b field fragment inside view reading
  apply (audit.result.allFields e seen b field fragment inside view reading).1
  rcases user with active | idle | ⟨row,hit,idle⟩
  · exact .inl active
  · exact .inr (List.mem_append_left _ idle)
  · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨row,hit,idle⟩))

open Lean in
run_elab do
  for name in #[`PrincipalEvent.checked,
      `PrincipalEvent.component,
      `PrincipalEvent.fund,
      `PrincipalEvent.atOperation,
      `PrincipalEvent.atEvent,
      `PrincipalEvent.exchange] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end PrincipalEvent
