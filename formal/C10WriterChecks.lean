/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverState
import NativeC10WriterStream

/-! A full selection for the signed reserve example, including the bytes
of the response and the path of the first transferred quantum. -/
namespace WriterChecks
open SoraSwap
open GuestCover (guest payment observation)
open CoverPayment
open IdentifierSamples (profile)
open ClientEcho (utf8)
open CodeC10WriterPrivacy (screen check Safe)
set_option Elab.async false
set_option maxHeartbeats 90000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 512

def record := CoverPayment.run opening authorize

open CodeC10IntervalOutput (hidden Hidden)
open CodeC10WriterPrivacy (text frames protect)
open SigningFiles (Bytes)

theorem large {needle : Bytes} (size : shown.length < needle.length) :
    Hidden [needle] shown := by
  rw [← hidden,CodeC10Intervals.fragments (P := CodeC10IntervalOutput.absent _)
    (fun _ => CodeC10IntervalOutput.prefixes)]
  intro bs cut w hit
  cases List.mem_singleton.mp hit
  have bound := cut.length_le
  have shorter := OutputEscapes.decode_size bs
  exact ⟨fun h => (Nat.not_le_of_lt size) (Nat.le_trans h.length_le bound),
    fun h => (Nat.not_le_of_lt size) (Nat.le_trans h.length_le (Nat.le_trans shorter bound))⟩

open BodyCodec (members render quote member)

theorem encodedSize (f : Submission.Fields) (v : String) (auth : f "authority" = some v) :
    shown.length < (BodyCodec.encode f).length := by
  have eq : ∃ ps, members f BodyCodec.keys = ("authority",v) :: ps := by
    simp only [members,BodyCodec.keys,List.filterMap_cons,auth,Option.map_some]
    exact ⟨_,rfl⟩
  obtain ⟨ps,h⟩ := eq
  have first : ∃ rest, '{' :: render (members f BodyCodec.keys) =
      ('{' :: quote "authority") ++ rest := by
    rw [h,render,List.map_cons]
    cases ps with
    | nil =>
      rw [List.map_nil,List.intercalate_singleton,member,List.append_assoc]
      exact ⟨_,rfl⟩
    | cons a as =>
      rw [List.map_cons,List.intercalate_cons_cons,member]
      simp only [List.append_assoc]
      exact ⟨_,rfl⟩
  obtain ⟨rest,prefixEq⟩ := first
  unfold BodyCodec.encode
  rw [Array.length_toList,prefixEq]
  change shown.length < (String.ofList (('{' :: quote "authority") ++ rest)).utf8ByteSize
  rw [String.ofList_append,String.utf8ByteSize_append]
  exact Nat.lt_of_lt_of_le (by decide +kernel) (Nat.le_add_right ..)

theorem deliverySize (d : BrowserSubmission.Delivery BrowserExample.context)
    (auth : d.wire.fields "authority" = some account) :
    shown.length < d.sent.req.body.length := by
  have link : d.wire.body = BodyCodec.encode d.wire.fields := by
    obtain ⟨_,_,_,_,_,_,_,eq⟩ :=
      DetachedSigning.linked ((BrowserSubmission.Input.send_iff ..).mp d.success).2.2
    exact eq.serialized
  change shown.length < d.wire.body.length
  rw [link]
  exact encodedSize _ _ auth

theorem requestSize : shown.length < ticket.request.body.length := by
  have same : ticket.fields = delivery.wire.fields := decoded
  exact deliverySize delivery ((congrFun same "authority").symm.trans requested.authority)

theorem networkSize : shown.length < ticket.request.network.length := by
  have len : ticket.request.network.length = 32 := delivery.sent.net.size
  rw [len]
  decide +kernel

theorem fieldsSize :
    (text modelCodecs ticket).all (fun w => decide (shown.length < w.length)) = true := by
  have same : ticket.fields = delivery.wire.fields := decoded
  rw [text,same]
  decide +kernel

theorem nonce : Hidden [ticket.request.nonce] shown := by
  rw [← hidden]
  change CodeC10Intervals.starts (CodeC10ArgumentOutput.clear [[65,66,67]]) shown = true
  decide +kernel

theorem screenReady {t : AssetIntent.Ticket} (sha : SignerAudit.Hashes)
    (req : shown.length < t.request.body.length) (short : shown.length < t.request.network.length)
    (secret : Hidden [t.request.nonce] shown)
    (wide : (text modelCodecs t).all (fun w => decide (shown.length < w.length)) = true) :
    Hidden (protect sha modelCodecs t) shown := by
  intro needle hit
  apply (show Hidden [needle] shown from ?_) needle List.mem_cons_self
  rcases List.mem_append.mp hit with inFrames|word
  · have mem := (List.mem_filter.mp inFrames).1
    unfold frames at mem
    rcases List.mem_cons.mp mem with h|h
    · rw [h]; exact large req
    rcases List.mem_cons.mp h with eq|eq
    · rw [eq]; exact secret
    rw [List.mem_singleton.mp eq]
    apply large
    simp only [CanonicalRequest.signed,Privacy.message,List.length_append]
    omega
  · exact large (of_decide_eq_true (List.all_eq_true.mp wide _ word))

theorem metadata : screen record.p.sha modelCodecs ticket ["amount"] shown = true :=
  Bool.and_eq_true_iff.mpr ⟨rfl,hidden.mpr
    (screenReady (t := ticket) _ requestSize networkSize nonce fieldsSize)⟩

theorem noSelection : screen record.p.sha modelCodecs ticket [] shown = false := rfl
theorem leak : screen record.p.sha modelCodecs ticket ["amount"]
    (shown ++ ticket.request.nonce) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have check := hidden.mp (Bool.and_eq_true_iff.mp h).2
  have mem : ticket.request.nonce ∈ protect record.p.sha modelCodecs ticket :=
    List.mem_append_left _ (List.mem_filter.mpr ⟨by simp [frames],rfl⟩)
  exact check _ mem _ ⟨shown,[],by simp⟩ _ _ .literal (List.infix_refl _) (List.infix_refl _)

theorem checked {n : Nat} {run : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {t : AssetIntent.Ticket} {vs : AssetValues.Values}
    (e : CodeC10IntervalOutput.signed run = some (t,vs))
    (ok : screen run.p.sha modelCodecs t ["amount"] shown = true) :
    check run modelCodecs ["amount"] shown = true := by
  rw [check,e,Option.any_some]
  exact ok

theorem guard : check record modelCodecs ["amount"] shown = true :=
  checked (run := record) (restoredFields paid) metadata

theorem complete : Safe profile chain modelCodecs guest record ticket shown :=
  CodeC10WriterPrivacy.safe requested abiChecked (protectedResponse paid).arguments guard

theorem funded : FundingReport.Report opening closing [payment.op] :=
  FundingReport.report (FundingJournal.executed paid)

theorem movement :
    FundingRoute.route opening closing [payment.op] 7 (0,.boundary 0) = some (1,.boundary 0) := by
  decide +kernel

def row : NativeC10Stream.Row := ⟨2,⟨profile,chain⟩,pair,record,auditPlan,1,none,shown⟩

theorem ready {a : NativeC10Stream.Row} {t : AssetIntent.Ticket} {vs : AssetValues.Values}
    {packets : List Bytes}
    (reads : NativeC10ReceiptOutput.matchesRead a.policy a.bytes = true)
    (credentials : CodeC10Intervals.check a.policy.forms a.policy.credentials
      (MultiSigner.events a.run.xs) a.policy.idle a.policy.texts a.bytes = true)
    (signed : CodeC10IntervalOutput.signed a.run = some (t,vs))
    (params : CodeC10ArgumentOutput.patterns a.codec.profile a.codec.network a.policy.forms
      vs a.policy.keys = some packets)
    (empty : a.call.2.children = []) (noHub : a.hub = none)
    (outside : (t.contract == "n3x.n3x_hub") = false)
    (silent : Hidden packets a.bytes)
    (allKeys : check a.run a.policy.forms a.policy.keys a.bytes = true)
    (valid : AssetIntent.Valid a.run.d.network a.run.d.users AssetSignatures.all t) :
    NativeC10WriterStream.publish [a] = some a.bytes := by
  apply NativeC10WriterStream.accepted.mpr
  constructor
  · refine NativeC10Stream.approved.mpr ⟨by simp,?_⟩
    intro b mem
    cases List.mem_singleton.mp mem
    simp only [NativeC10Stream.inspect,reads,credentials,signed,params,Option.any_some,
      empty,CodeC10IntervalOutput.gather,noHub,outside,Bool.false_and,Bool.not_false,
      Bool.and_true,Bool.true_and,List.flatMap_nil,List.append_nil]
    exact hidden.mpr silent
  · intro b mem
    cases List.mem_singleton.mp mem
    simp only [NativeC10WriterStream.inspect,allKeys,Bool.true_and,signed,Option.any_some]
    exact AssetIntent.check_iff.mpr valid

theorem accepted :
    NativeC10WriterStream.publish [row] = some shown := by
  have reads : NativeC10ReceiptOutput.matchesRead auditPlan shown = true := by decide +kernel
  exact ready (a := row) (t := ticket) reads checkedBytes (restoredFields paid) amountForms
    rfl rfl rfl amountHidden guard requested

theorem automatic {n : Nat} {r : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {vs : AssetValues.Values} {plan : NativeC10ReceiptOutput.Plan n}
    (found : CodeC10IntervalOutput.signed r = some (ticket,vs)) :
    NativeC10Hub.protectAll plan r = NativeC10Hub.extend plan ticket := by
  rw [NativeC10Hub.protectAll,found]

def blank := {auditPlan with keys := []}

theorem selects : NativeC10Hub.protectAll blank record = auditPlan :=
  automatic (r := record) (plan := blank) (restoredFields paid)

variable {tr : NativeC10Privacy.View 2}
open GuestChildren (env)
open GuestCover (seed)
open CodeC10PriceSchedule (production)
variable {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}

theorem nativeRelease
    (valid : CodeC10Queue.Valid CodeC10HostQueue.change q.queued) (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names literals guest output.principals
      record [host observation] tr = true) :
    NativeC10Writer.release profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w query fees q names literals 1 [] [] [] [] [reading]
      (trace opening authorize inventory) [observation] tr blank = some shown := by
  obtain ⟨rows,prices,log,success⟩ := gateView paid valid gate
  have tags : [stamped.origin] = tr.host.rows.map CodeC10HostQueue.Effect.origin := by
    rw [rows]; rfl
  refine NativeC10Writer.accepted.mpr
    ⟨_,_,(fromRetained paid).mpr ⟨⟨tags,caller⟩,gate⟩,?_,?_⟩
  · change NativeC10ReceiptOutput.render profile chain 1 (trace opening authorize inventory) tr
      (NativeC10Hub.protectAll blank record) outputReceipt = some shown
    rw [selects]
    exact exactOutput paid prices success
  · change check record blank.forms (NativeC10Hub.protectAll blank record).keys shown = true
    rw [selects]
    exact guard

open Lean in
run_elab do
  for name in #[`WriterChecks.nativeRelease, `WriterChecks.accepted, `WriterChecks.leak, `WriterChecks.noSelection,
      `WriterChecks.complete, `WriterChecks.funded, `WriterChecks.movement] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WriterChecks
