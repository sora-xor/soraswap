/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmOrigin
import SoraSwap.CodeC10ArgumentPayment

/-! Launch the selected pool or router entry from its browser payload.
Selection uses one batch from the reviewed history and checks every
matching send in the entire event stream. Read the installed argument
record back from the guest and reissue the approved instructions. -/
namespace SoraSwap.CodeC10DlmmLaunch
open SignerTimeline (Population Event)
open MultiSigner (Directory Step events ledger)
open PostedHistory (Policy Batch batch)
open CodeC10DlmmOrigin (Source Signed)
open CodeC10DlmmSequence (Audited Bundle)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmWitness (Frame)
open CodeC10ArgumentBrowser (Seed prepare unpack launch)
open CodeC10ArgumentSelection (select)
open CodeC10ArgumentPayment (values)
open CodeC10GuestCalls (Invocation)
open BrowserSubmission (Delivery)
open StatePoint (Store)
open StateCell (Codec)
open LiquidityPosted (Manager State)
open DlmmVerify (Observation)
open DlmmReturn (Notice)

variable {n : Nat} {p : Population}

def start (codec : Codec) (users : Directory) (e : Seed) (b : Batch n)
    (es : List (Event p)) : Option Invocation := do
  let payload ← select codec.profile codec.network users e [b] es
  let call ← unpack payload
  launch e call.arguments

def reissue (codec : Codec) (d : Policy n) (b : Batch n) (j : Invocation) := do
  let a ← PostedHistory.lookup d b
  let vs ← values codec.profile codec.network j a
  a.lines.mapM (AssetInstruction.issue d.resolve (d.users a.ticket.key).account vs)

variable {codec : Codec} {users : Directory} {e : Seed} {b : Batch n}
    {es : List (Event p)} {j : Invocation} {k : Nat} {req : CanonicalRequest.Request}
    {delivery : Delivery (p.context k)}

theorem prepared (tag : b.tag = some (k,req)) (hit : Event.send k (.browser delivery) ∈ es)
    (sent : req = delivery.sent.req) (pass : start codec users e b es = some j) :
    select codec.profile codec.network users e [b] es = some delivery.exchange.localPayload ∧
    prepare codec.profile codec.network users k delivery e = some j := by
  obtain ⟨payload,chosen,next⟩ := Option.bind_eq_some_iff.mp pass
  have auth := CodeC10ArgumentSelection.selected rfl tag hit sent chosen
  obtain ⟨ticket,source,more⟩ := Option.bind_eq_some_iff.mp auth
  obtain ⟨_,name,more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,checked,bytes⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj bytes
  refine ⟨chosen,Option.bind_eq_some_iff.mpr ⟨ticket,source,?_⟩⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,name,Option.bind_eq_some_iff.mpr ⟨_,checked,next⟩⟩

theorem disagreement {other : Delivery (p.context k)} (tag : b.tag = some (k,req))
    (first : Event.send k (.browser delivery) ∈ es) (a : req = delivery.sent.req)
    (second : Event.send k (.browser other) ∈ es) (c : req = other.sent.req)
    (different : delivery.exchange.localPayload ≠ other.exchange.localPayload) :
    start codec users e b es = none := by
  cases pass : start codec users e b es with
  | none => rfl
  | some j =>
    have l := (prepared tag first a pass).1
    have r := (prepared tag second c pass).1
    exact False.elim (different (Option.some.inj (l.symm.trans r)))

theorem refused (tag : b.tag = some (k,req)) (hit : Event.send k (.browser delivery) ∈ es)
    (sent : req = delivery.sent.req)
    (failed : prepare codec.profile codec.network users k delivery e = none) :
    start codec users e b es = none := by
  cases pass : start codec users e b es with
  | none => rfl
  | some j => rw [(prepared tag hit sent pass).2] at failed; cases failed

structure Bound (d : Policy n) (opening : Ledger.State n) (xs : List (Step p n))
    (o : Observation n) (row : Notice n) (codec : Codec) (e : Seed) (j : Invocation) : Prop where
  signed : Signed d opening xs o.posted row.ticket
  approval : ∃ a, PostedHistory.lookup d o.posted = some a ∧ a.ticket = row.ticket
  source : j.source.name = o.posted.name
  root : row.ticket.root = j.source.name
  method : row.ticket.method = j.root.method
  actor : d.resolve.account (d.users row.ticket.key).account = some row.actor
  delivery : ∃ l x r after req v sig vs,
    xs = l ++ .invoke x :: r ∧ o.posted = batch x ∧
    Ledger.run x.inv.auth (ledger opening l) x.inv.ops = some after ∧ x.inv.ops ≠ [] ∧
    x.tag = some (row.ticket.key,req) ∧ Event.send row.ticket.key (.browser v) ∈ events l ∧
    row.ticket.request = req.val ∧ req.val = v.sent.req ∧ BrowserSubmission.Bound v sig ∧
    WriterBody.prepared d.users row.ticket.key v.prep = some (WriterBody.input row.ticket) ∧
    WriterBody.restore d.users row.ticket.key v.sent.req = some row.ticket ∧
    select codec.profile codec.network d.users e [o.posted] (events xs) =
      some v.exchange.localPayload ∧
    prepare codec.profile codec.network d.users row.ticket.key v e = some j ∧
    AssetValues.decode row.ticket.args row.ticket.signature.params = some vs ∧
    CodeC10ArgumentBrowser.Bound codec.profile codec.network v row.ticket vs e j
  instructions : reissue codec d o.posted j = some o.posted.ops

variable {xs : List (Step p n)} {opening : Ledger.State n} {d : Policy n}
    {names : Names} {manager : Manager n} {s z : State n} {db : Store}
    {fs : List Frame} {bs : List Bundle} {ks : List Codec} {os : List (Observation n)}
    {rs : List (Notice n)} {i : Nat} {row : Notice n} {o : Observation n}

theorem bound (history : Source d opening xs os)
    (run : Audited names manager s z db fs bs ks os rs)
    (hit : rs[i]? = some row) (entry : os[i]? = some o) (found : ks[i]? = some codec)
    (pass : start codec d.users e o.posted (events xs) = some j) :
    Bound d opening xs o row codec e j := by
  obtain ⟨_,_,_,_,_,c,obs,_,_,_,_,hc,ho,checked⟩ := run.indexed i row hit
  cases Option.some.inj (hc.symm.trans found)
  cases Option.some.inj (ho.symm.trans entry)
  have member := List.mem_of_getElem? ho
  obtain ⟨_,_,audit⟩ := history.audit
  obtain ⟨a,lookup,signed⟩ := CodeC10DlmmOrigin.signed audit
    (history.ordered.subset (List.mem_map_of_mem member))
  obtain ⟨_,prior,eq⟩ := checked.paid.assigned
  have policy := history.policy o member
  rw [policy,← checked.source,lookup] at prior
  cases Option.some.inj prior
  have actor := checked.paid.authority
  rw [policy] at actor
  have record := signed
  obtain ⟨_,_,l,x,r,after,request,split,batchEq,ran,active,tag,body,_,v,sig,sent,same,
    browser,input⟩ := signed
  have approved := PostedHistory.lookup_iff.mp lookup
  have ticket := WriterBody.restored (batchEq ▸ approved) tag
  rw [same] at ticket
  have marked : o.posted.tag = some (a.ticket.key,request.val) := by rw [batchEq,batch,tag]; rfl
  have before : Event.send a.ticket.key (.browser v) ∈ events xs := by
    rw [split]
    simpa [events] using Or.inl
      (b := Event.send a.ticket.key (.browser v) ∈ events r) sent
  obtain ⟨payload,initialized⟩ := prepared marked before same pass
  obtain ⟨_,_,_,name,issued⟩ := approved
  obtain ⟨vs,decoded,ops⟩ := issued.issued
  have arg := CodeC10ArgumentBrowser.bound audit.source.abi issued.valid decoded ticket initialized
  refine ⟨eq ▸ record,⟨a,lookup,eq⟩,?_,?_,?_,actor,?_,?_⟩
  · exact arg.root.symm.trans (issued.valid.name.symm.trans name)
  · rw [← eq]; exact arg.root
  · rw [← eq]; exact arg.method
  · rw [← eq]
    exact ⟨l,x,r,after,request,v,sig,vs,split,batchEq,ran,active,tag,sent,body,same,
      browser,input,ticket,payload,initialized,decoded,arg⟩
  · obtain ⟨_,_,_,_,_,state,executed,back,_⟩ := arg.args
    have recovered : values codec.profile codec.network j a = some vs := by
      rw [values,executed]
      exact back
    simp only [reissue,lookup,recovered,Option.bind_eq_bind,Option.bind_some]
    exact ops

end SoraSwap.CodeC10DlmmLaunch
