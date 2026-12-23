/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PrincipalPosition
import SoraSwap.FirstCustody

/-! Identify one approved row by its actual cut. The source site, live
C10 service, spending authorization and signing logs refer to the same
browser invocation, even when its operation list has repeated values. -/
namespace SoraSwap.C10PrincipalCustody
open CodeC10Exposure (Run Literals)
open CodeC10HostFrame (Word)
open CodeC10Events (Event Valid service)
open NativeC10Single (Single)
open NativeC10Package (Record)
open NativeC10Requests (Bound)
open MultiSigner (Row events journal ledger)
open WriterCustody (Sessions Audited)
open NativeC10ChildReceipt (Transcript)
open CodeC10HostQueue (Input)
open SigningFiles (Bytes)
open CanonicalRequest (Accepted)
set_option Elab.async false

variable {n : Nat} {files : List CodeC10Policy.Loaded} {table : CodeC10Dispatch.Table}
  {bundle : List AssetAccess.Entry} {codes : List Nat} {messages : List Bytes}
  {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
  {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
  {enc : NativeOwnerRules.Encoding} {chain : UInt16} {m : NativeScale.Layout n}
  {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
  {d : NativeC10Routing.Domains} {w v : NativeProgram.Store}
  {r : Run n Word} {xs : List (Input n)} {tr : NativeC10Privacy.View n}
  {captures : List (List NativeC10Route.Site)} {names : CodePublicFrame.Names n} {lit : Literals}
  {cs : List NativeProgram.Call} {rs : List NativeDirect.Row} {log : List Iroha.LedgerEvent}
  {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : Accepted}
  {before after : List (Row n)} {row : Row n} {event : Event Word String}
  {sessions : Sessions r.p}

def At (files : List CodeC10Policy.Loaded) (table : CodeC10Dispatch.Table)
    (r : Run n Word) (sessions : Sessions r.p) (call : MultiSigner.Call n)
    (a : AssetPermit.Approval n) (req : Accepted)
    (before : List (Row n)) (row : Row n) (after : List (Row n)) (event : Event Word String) :=
  ∃ l rest u z site b,
    WriterReceipt.Receipt r.d r.s r.xs before row after l call rest
      (before.map Row.op) (after.map Row.op) u z (ledger r.s r.xs) a req ∧
    SharedSafety.Secure r.xs l rest (ledger r.s r.xs) a.ticket.key req ∧
    FirstCustody.Evidence sessions r.d r.xs l rest a.ticket req ∧
    (r.m.word a.ticket)[before.length]? = some site ∧
    AssetBinding.bind AssetBindings.all site = some b ∧
    r.calls[before.length]? = some event ∧ Valid files event ∧
    CodeC10Coverage.Covered files table event.image event.card ∧
    CodeC10Receipt.Witness (SourceAudit.fromModel r.d r.m r.ticks) a.ticket before.length
      event.card site b row.op ∧ CodePublicFrame.Matches r.d.resolve row.op (service event)

theorem atRow (coverage : CodeC10Custody.Captured files bundle table)
    (rec : Record files codes bundle table messages ctx hist states i enc chain m protect limit
      strict d w v r xs tr captures names lit cs rs log call a req)
    (seen : Audited sessions (events r.xs))
    (coherent : SharedSafety.Coherent (events r.xs))
    (clear : SharedCheck.accepted r.s r.xs = true)
    (cut : journal r.s r.xs = before ++ row :: after)
    (hit : r.calls[before.length]? = some event) :
    At files table r sessions call a req before row after event := by
  unfold CodeC10Custody.Captured at coverage
  have h := (coverage rec.checked seen).1 before row after cut
  have paid : SharedSafety.accept r.d.users r.s r.xs (WriterAudit.permits r.d) = true :=
    Bool.and_eq_true_iff.mpr ⟨clear,rec.checked.audit.audit⟩
  obtain ⟨l,x,rest,left,right,u,z,last,other,q,site,b,e,rc,secure,first,step,source,
    loc,valid,covered,witness,frame⟩ := FirstCustody.recorded seen coherent paid h
  cases Option.some.inj (loc.symm.trans hit)
  have single := rec.receipt.browser
  have one : NativeC10Single.count r.xs = 1 := by rw [NativeC10Single.count,single.one]; rfl
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ :=
    NativeC10Single.fixed one single.identified single.one single.items
      (PostedHistory.lookup_iff.mp single.approved) cut rc
  rw [List.length_map] at step witness
  exact ⟨l,rest,u,z,site,b,rc,secure,first,step,source,loc,valid,covered,witness,frame⟩


theorem At.origin (h : At files table r sessions call a req before row after event) :
    ∃ j delivery pre post,
      FirstCustody.First (events r.xs) a.ticket.key req pre j delivery post ∧
      WriterDisclosure.Fields r.p a.ticket j delivery ∧
      KeyCustody.Evidence r.p a.ticket.key req j delivery (sessions pre j delivery) ∧
      ∀ prior k other later, FirstCustody.First (events r.xs) a.ticket.key req prior k other later →
        pre = prior ∧ j = k ∧ HEq delivery other ∧ post = later ∧
          sessions pre j delivery = sessions prior k other := by
  obtain ⟨_,_,_,_,_,_,_,_,covered,_⟩ := h
  obtain ⟨j,delivery,pre,_,_,_,fields,_,first,_,proof,fixed⟩ := covered
  exact ⟨j,delivery,pre,_,first,fields,proof,fixed⟩

theorem atPosition
    {read : NativeC10Live.Observe} {e : CodeC10HostQueue.Effect n} {pre : List NativeProgram.Call}
    {c : NativeProgram.Call} {native : NativeDirect.Row} {x y : NativeProgram.Store}
    (coverage : CodeC10Custody.Captured files bundle table)
    (rec : Record files codes bundle table messages ctx hist states i enc chain m protect limit
      strict d w v r xs tr captures names lit cs rs log call a req)
    (seen : Audited sessions (events r.xs))
    (coherent : SharedSafety.Coherent (events r.xs))
    (clear : SharedCheck.accepted r.s r.xs = true)
    (cut : journal r.s r.xs = before ++ row :: after)
    (hit : r.calls[before.length]? = some event)
    (step : NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y) :
    At files table r sessions call a req before row after event ∧
    Bound i (read before.length x) enc chain r.p r.d a req ∧
    Bound i (read (before.length + 1) y) enc chain r.p r.d a req ∧
    CodeJournal.predicted (SourceAudit.fromModel r.d r.m r.ticks) a.ticket before.length =
      some row.op := by
  have h := atRow coverage rec seen coherent clear cut hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,witness,_⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rc,prior,later⟩ := step.signed
  have single := rec.receipt.browser
  have one : NativeC10Single.count r.xs = 1 := by rw [NativeC10Single.count,single.one]; rfl
  obtain ⟨_,rfl,rfl,_⟩ :=
    NativeC10Single.fixed one single.identified single.one single.items
      (PostedHistory.lookup_iff.mp single.approved) cut rc
  exact ⟨atRow coverage rec seen coherent clear cut hit,prior,later,witness.prediction⟩

/-- Aliases can have distinct deliveries. The first release nevertheless
agrees with the authorized delivery on the signature and transaction. -/
theorem At.signed (h : At files table r sessions call a req before row after event)
    (codec : ∀ i, r.p.fields i = BodyCodec.decode)
    {direct : BrowserSubmission.Delivery (r.p.context a.ticket.key)} {sig : String}
    (sameRequest : req.val = direct.sent.req) (bound : BrowserSubmission.Bound direct sig) :
    ∃ j delivery pre post,
      FirstCustody.First (events r.xs) a.ticket.key req pre j delivery post ∧
      KeyCustody.Evidence r.p a.ticket.key req j delivery (sessions pre j delivery) ∧
      BrowserSubmission.Bound delivery sig ∧
      delivery.exchange.localPayload = direct.exchange.localPayload := by
  obtain ⟨_,_,_,_,_,_,_,_,covered,_⟩ := h
  obtain ⟨j,b,pre,_,issued,_,_,_,first,_,proof,_⟩ := covered
  obtain ⟨ok,_,_,_,_,same⟩ := SharedSafety.agreement codec issued sameRequest bound
  refine ⟨j,b,pre,_,first,proof,ok,?_⟩
  have left : b.exchange.localPayload = b.exchange.draft.payload := ok.evidence.matchPayload
  have right : direct.exchange.localPayload = direct.exchange.draft.payload := bound.evidence.matchPayload
  rw [left,right,b.draft,direct.draft]
  exact same

end SoraSwap.C10PrincipalCustody

open Lean in
run_elab do
  for name in #[
      `SoraSwap.C10PrincipalCustody.atRow,
      `SoraSwap.C10PrincipalCustody.At.origin,
      `SoraSwap.C10PrincipalCustody.atPosition,
      `SoraSwap.C10PrincipalCustody.At.signed] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

