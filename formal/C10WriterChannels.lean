/- SPDX-License-Identifier: Apache-2.0 -/
import C10WriterCredentials

/-! Check the whole signed argument list, metadata, child calls, hub
evidence and signer data on all selected outputs for all writers.
Each row keeps the same ticket on every output. -/
namespace WriterChannels
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (Secured)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WriterCredentials (outputs Confidential)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}
variable {s : Ledger.State n}

def screen (rows : List Row) (out : Bytes) :=
  rows.all fun a => NativeC10Stream.inspect a out && NativeC10WriterStream.inspect a out

def release (enc : Encoding) (s : Ledger.State n) (steps : List (Step p n))
    (forms : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (ps : List Packet) (rows : List Row) (order : List (Option Channel)) :=
  (WriterCredentials.release enc s steps forms secrets idle texts ps rows order).filter fun bytes =>
    (outputs bytes ps order).all (screen rows)

theorem accepted :
    release enc s steps forms secrets idle texts ps rows order = some raw ↔
    WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw ∧
    ∀ out ∈ outputs raw ps order, ∀ a ∈ rows,
      NativeC10Stream.inspect a out = true ∧ NativeC10WriterStream.inspect a out = true := by
  simp only [release,Option.filter_eq_some_iff,List.all_eq_true,screen,Bool.and_eq_true]

structure Protected (p : Population) (steps : List (Step p n))
    (forms : Codecs) (secrets : Credentials) (idle : List Nat) (texts : List String)
    (rows : List Row) (out : Bytes) : Prop where
  credentials : Confidential p (events steps) forms secrets idle texts rows out
  each : ∀ a ∈ rows, ∀ tr t, NativeC10Stream.Receipt a tr t → Secured a t out

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows)
    (pass : release enc s steps forms secrets idle texts ps rows order = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s w endStore steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    ∀ out ∈ outputs raw ps order, Protected p steps forms secrets idle texts rows out := by
  obtain ⟨prior,read⟩ := accepted.mp pass
  obtain ⟨funding,published,_⟩ := WriterCredentials.audited history prior
  refine ⟨funding,published,fun out hit =>
    ⟨WriterCredentials.confidential history prior hit,?_⟩⟩
  intro a mem tr t recd
  obtain ⟨stream,fields⟩ := read out hit a mem
  exact NativeC10WriterStream.channel abiChecked stream fields recd

theorem indexed {a : Row} {i : Nat}
    (pub : Published chain bs rows raw)
    (all : ∀ out ∈ outputs raw ps order, Protected p steps forms secrets idle texts rows out)
    (hit : rows[i]? = some a) :
    ∃ b tr t, bs[i]? = some b ∧ NativeC10Stream.Receipt a tr t ∧
      NativeC10WriterHistory.Bound chain b a t ∧
      ∀ out ∈ outputs raw ps order, Secured a t out := by
  obtain ⟨b,tr,t,atBatch,seen,bind,_⟩ := pub.each i a hit
  exact ⟨b,tr,t,atBatch,seen,bind,fun _ h =>
    (all _ h).each a (List.mem_of_getElem? hit) tr t seen⟩

theorem withheld {a : Row} {tr : NativeC10Privacy.View a.n} {t : AssetIntent.Ticket}
    {key value : String} {out bs' view piece : Bytes}
    (prior : WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw)
    (member : a ∈ rows) (recd : NativeC10Stream.Receipt a tr t) (arg : (key,value) ∈ t.args)
    (selected : out ∈ outputs raw ps order)
    (cut : List.IsInfix bs' out) (reading : CurlRelease.Reading bs' view)
    (fragment : List.IsInfix piece view) (echo : List.IsInfix (ClientEcho.utf8 value) piece) :
    release enc s steps forms secrets idle texts ps rows order = none := by
  cases h : release enc s steps forms secrets idle texts ps rows order with
  | none => rfl
  | some raw' =>
    obtain ⟨same,proof⟩ := accepted.mp h
    cases Option.some.inj (prior.symm.trans same)
    obtain ⟨read,pass⟩ := proof out selected a member
    have secure := NativeC10WriterStream.channel abiChecked read pass recd
    exact (secure.full.arguments.text arg cut reading fragment echo).elim

open CodeC10Events (Event)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run Checked)
open NativeC10Single (Single)
open NativeC10Journal (locate)
open AssetIntent (Ticket)
open PostedHistory (Policy lookup batch)

variable {b : Batch n} {a : Row} {i j : Nat} {op : Ledger.Op n}


/-- A physical C10 event indexed by both receipt and local posting.
The card belongs to the compiled file. The frame describes the exact
asset, accounts and quantity under the approved resolver. -/
structure Located (d : Policy n) (ticket : Ticket) (e : Event Word String)
    (op : Ledger.Op n) : Prop where
  valid : CodeC10Events.Valid compiled e
  site : e.card ∈ CodeC10Catalog.book
  frame : CodePublicFrame.Matches d.resolve op (CodeC10Events.service e)
  kind : e.card.op = AssetTrace.kind op.action
  origin : ∃ f ∈ AssetBindings.all, ∃ labels calls write,
    f.name = ticket.signature.root ∧
    AssetBinding.Chain AssetBindings.all e.card.ordinal e.card.op f labels calls write ∧
    e.card.name = AssetOperands.writer ticket.signature.root calls

structure Traced (b : Batch n) (row : Row) (d : Policy n) (ticket : Ticket) : Prop where
  policy : NativeC10DlmmRead.policy n row = some d
  approved : ∃ a, lookup d b = some a ∧ a.ticket = ticket
  count : row.run.calls.length = b.ops.length
  location : ∀ (j : Nat) op, b.ops[j]? = some op →
    ∃ e, row.run.calls[j]? = some e ∧ Located d ticket e op

theorem physical {r : Run n Word} {call : MultiSigner.Call n}
    {inv read domains names lit approval req}
    (h : Checked compiled bundle names lit r)
    (one : Single inv read enc chain layout domains w r call approval req)
    (hit : call.inv.ops[j]? = some op) :
    ∃ e, r.calls[j]? = some e ∧ Located r.d approval.ticket e op := by
  have atRow : (MultiSigner.journal r.s r.xs)[j]? =
      some (MultiSigner.Row.mk call.tag call.inv.entry op) := by
    rw [one.items,List.getElem?_map,hit]; rfl
  obtain ⟨before,row,after,cut,len,entry⟩ := locate (List.getElem?_eq_some_iff.mp atRow).choose
  have same := Option.some.inj (entry.symm.trans atRow)
  subst row
  subst j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,receipt,_⟩ := one.each _ _ _ cut
  have here := NativeC10Approval.line h one cut
  obtain ⟨vs,line,site,binding,_,lineOk,_,_⟩ := here.source
  have bind := lineOk.binding
  have chain := lineOk.chain
  rw [h.functions] at bind chain
  obtain ⟨f,fn,labels,name,_,_,path⟩ := chain
  have bound : before.length < r.calls.length := by
    rw [h.capture.count,cut,List.length_append,List.length_cons]; omega
  let e := r.calls[before.length]
  have seen : r.calls[before.length]? = some e := List.getElem?_eq_some_iff.mpr ⟨bound,rfl⟩
  have live := h.valid e (List.mem_of_getElem? seen)
  have host := h.capture.host _ _ _ _ cut seen
  have pos := CodeC10Capture.position (h.entries.symm ▸ imageCoverage)
    h.functions h.audit live cut host
  have frame := CodeC10Recording.matched imageCoverage live pos
  have kind : e.card.op = AssetTrace.kind op.action := frame.1
  have atSite := lineOk.position
  have localSite : (r.m.word approval.ticket)[(before.map MultiSigner.Row.op).length]? = some site :=
    by rwa [List.length_map]
  obtain ⟨label,ordinal,_⟩ := host _ _ _ _ _ _ _ _ _ _ receipt _ _ localSite bind
  have correct : site.kind = AssetTrace.kind op.action := by
    obtain ⟨_,_,_,_,kindAt,_⟩ := CodeApproval.terminal path fn
    exact kindAt.symm.trans lineOk.source.matched.kind
  exact ⟨e,seen,live,(CodeC10Entry.member.mp live.record).1,frame,kind,f,fn,labels,
    binding.calls,binding.write,name,by rw [ordinal,kind,← correct]; exact path,label⟩

theorem traced
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows)
    (batchAt : bs[i]? = some b) (rowAt : rows[i]? = some a) :
    ∃ d ticket, Traced b a d ticket := by
  induction history generalizing i with
  | nil => simp at batchAt
  | @cons ctx hist states inv limit d u v last run xs tr caps ids lit cs rows' log call approval req
      tail rest bs ps rows profile pair plan hub raw fuel record _ _ _ _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj (show some (batch call) = some b from batchAt)
      simp only [List.getElem?_cons_zero,Option.some.injEq] at rowAt
      subst a
      have one := record.receipt.browser
      refine ⟨run.d,approval.ticket,?_,⟨approval,one.approved,rfl⟩,?_,?_⟩
      · simp [NativeC10DlmmRead.policy]
      · simp only [record.checked.capture.count,one.items,List.length_map,batch]
      · exact fun _ _ hit => physical record.checked one hit
    | succ i => exact ih batchAt rowAt

theorem eventAt {d : Policy n} {ticket : Ticket}
    (seen : Traced b a d ticket) (hit : b.ops[j]? = some op) :
    ∃ e, a.run.calls[j]? = some e ∧ Located d ticket e op ∧
      ∀ card ∈ CodeC10Catalog.book, card.key = e.card.key → card = e.card := by
  obtain ⟨e,atCall,site⟩ := seen.location j op hit
  exact ⟨e,atCall,site,fun _ card => CodeC10Catalog.key card site.site⟩

/-- Conversely no extra service can appear in the recorded list. -/
theorem operationAt {d : Policy n} {ticket : Ticket} {e : Event Word String}
    (seen : Traced b a d ticket) (hit : a.run.calls[j]? = some e) :
    ∃ op, b.ops[j]? = some op ∧ Located d ticket e op := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [seen.count] at lt
  have opAt : b.ops[j]? = some b.ops[j] := List.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩
  obtain ⟨_,atCall,live⟩ := seen.location j _ opAt
  cases Option.some.inj (atCall.symm.trans hit)
  exact ⟨_,opAt,live⟩

/-- A linked batch cannot lose an operation through a short list of
auxiliary frame fields. Its observed call count fixes the zip length. -/
theorem rendered {b : Batch n} {op : Ledger.Op n}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows)
    (h : b ∈ bs) (pay : op ∈ b.ops) :
    ∃ names extra, CodeC10Events.expand (CodePublicFrame.render names op extra) ∈ ps := by
  induction history with
  | nil => contradiction
  | @cons ctx hist states i limit d w v z run xs tr caps names lit cs rs log call a req
      tail rest bs packets rows profile pair plan hub raw fuel record net released state more ih =>
    rcases List.mem_cons.mp h with rfl | later
    · let os := CodeC10Exposure.ops run
      let input := NativeC10Verification.publicInput run xs
      let extras := CodeC10Exposure.rebuild lit (os.map fun o => AssetTrace.kind o.action) input.homes
      have bound : (List.zipWith (CodePublicFrame.render names) os extras).length = os.length := by
        have count := congrArg List.length record.predicted
        change (CodeC10Privacy.projected names os extras).length = _ at count
        rw [CodeC10Privacy.projected,List.length_map,List.length_map,
          record.checked.capture.count] at count
        rw [count]
        exact (List.length_map (f := MultiSigner.Row.op)).symm
      have seen : op ∈ os := by
        unfold os
        rw [record.receipt.browser.operations]
        exact pay
      obtain ⟨j,live,hit⟩ := List.mem_iff_getElem.mp seen
      have valid := bound.symm ▸ live
      have member := List.getElem_mem (l := List.zipWith (CodePublicFrame.render names) os extras) valid
      rw [List.getElem_zipWith,hit] at member
      exact ⟨names,_,List.mem_append_left _ (List.mem_map_of_mem member)⟩
    · obtain ⟨who,extra,member⟩ := ih later
      exact ⟨who,extra,List.mem_append_right _ member⟩

/-- Mint and burn amounts occur verbatim in the mandatory frame
channel, independently of the account and asset spellings. -/
theorem frameAmount {b : Batch n} {op : Ledger.Op n} {x : Fin n} {q : Nat}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s w endStore steps ts bs ps rows)
    (h : b ∈ bs) (pay : op ∈ b.ops)
    (action : op.action = .mint x q ∨ op.action = .burn x q) :
    List.IsInfix (ClientEcho.utf8 (AssetNumber.magnitude q)) (CodeC10Privacy.stream .frame ps) := by
  obtain ⟨names,extra,member⟩ := rendered history h pay
  have field : AssetNumber.magnitude q ∈ ps.flatMap (CodeC10Privacy.fields .frame) := by
    refine List.mem_flatMap.mpr ⟨_,member,?_⟩
    rcases action with eq | eq <;>
      simp [CodeC10Privacy.fields,CodeC10Events.expand,CodePublicFrame.render,eq]
  have chunk : ClientEcho.utf8 (AssetNumber.magnitude q) ∈
      (CodeC10Privacy.chunks .frame ps).map Prod.snd :=
    List.mem_map_of_mem (List.mem_map_of_mem field)
  obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp chunk
  rw [CodeC10Privacy.stream,eq,List.flatten_append,List.flatten_cons,← List.append_assoc]
  exact List.infix_append _ _ _

open Lean in
run_elab do
  for name in #[`WriterChannels.accepted,
      `WriterChannels.secured,
      `WriterChannels.indexed,
      `WriterChannels.withheld,
      `WriterChannels.physical,
      `WriterChannels.traced,
      `WriterChannels.eventAt,
      `WriterChannels.operationAt,
      `WriterChannels.rendered,
      `WriterChannels.frameAmount] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WriterChannels
