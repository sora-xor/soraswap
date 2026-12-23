/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Exposure
import SoraSwap.WriterCustody

/-!
Bind the same approved ledger transition to its charged browser, signing
descriptors and C10 instruction. A static receipt needs no machine log.
When supplied, a capture fixes the event at that exact journal offset.
-/
namespace SoraSwap.CodeC10Custody
open MultiSigner (Row Step events journal ledger)
open CodeC10Exposure (Run Checked Literals)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Valid observed service)
open CodeC10Receipt (Witness)
open CodePublicFrame (Names extra reader)
open CodeC10Privacy (stream)
open SourceAudit (Reviewed fromModel)
open WriterCustody (Sessions Audited)
open AssetIntent (Ticket)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)

variable {n : Nat} {α : Type} {p : Population} {xs : List (Step p n)}
  {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {ticks : Ticket → Option (SourceBatch.Tick n)}
  {s : Ledger.State n} {files : List Loaded} {table : Table} {entries : List AssetAccess.Entry}
  {before after : List (Row n)} {row : Row n} {logs : Sessions p}

def Sent (logs : Sessions p) (d : PostedHistory.Policy n) (l : List (Step p n))
    (t : Ticket) (q : Accepted) (j : Nat) (delivery : BrowserSubmission.Delivery (p.context j)) :=
  WriterKey.Signed (p := p) d.users t.key q (WriterBody.input t) j delivery ∧
  WriterDisclosure.Fields p t j delivery ∧
  ∃ pre post, events l = pre ++ .send j (.browser delivery) :: post ∧
    KeyCustody.Evidence p t.key q j delivery (logs pre j delivery)

def Charged (logs : Sessions p) (d : PostedHistory.Policy n) (s : Ledger.State n)
    (xs l r : List (Step p n)) (final : Ledger.State n) (t : Ticket) (q : Accepted) :=
  CredentialBinding.Uses (events xs) t.key ∧
  (∃ delivery, Sent logs d l t q t.key delivery) ∧
  (SharedSafety.Coherent (events xs) →
    SharedSafety.accept d.users s xs (WriterAudit.permits d) = true →
    SharedSafety.Secure xs l r final t.key q ∧
    ∃ j delivery, SharedSafety.Earliest l t.key q j delivery ∧ Sent logs d l t q j delivery)

theorem charged {l r : List (Step p n)} {x : MultiSigner.Call n} {u v final : Ledger.State n}
    {a : AssetPermit.Approval n} {q : Accepted} {left right : List (Ledger.Op n)}
    (audit : Reviewed d m ticks s xs) (seen : Audited logs (events xs))
    (rc : WriterReceipt.Receipt d s xs before row after l x r left right u v final a q) :
    Charged logs d s xs l r final a.ticket q := by
  obtain ⟨_,_,_,_,approved⟩ := rc.approved
  have prior : events xs = events l ++ events r := by
    rw [rc.history,events,List.filterMap_append]; rfl
  have bind : ∀ j delivery,
      WriterKey.Signed (p := p) d.users a.ticket.key q (WriterBody.input a.ticket) j delivery →
      .send j (.browser delivery) ∈ events l → Sent logs d l a.ticket q j delivery := by
    intro j delivery signed mem
    obtain ⟨pre,post,loc⟩ := List.append_of_mem mem
    have verified := seen pre j delivery (post ++ events r) (by
      rw [prior,loc,List.append_assoc,List.cons_append])
    exact ⟨signed,WriterDisclosure.verified audit.source.abi approved.valid rc.request
      (audit.codec j) signed,pre,post,loc,KeyCustody.signedBy signed verified⟩
  obtain ⟨delivery,sig,mem,same,bound,prepared⟩ := rc.browser
  have signed : WriterKey.Signed (p := p) d.users a.ticket.key q (WriterBody.input a.ticket)
      a.ticket.key delivery := by
    refine ⟨rfl,rfl,same,prepared,sig,bound,bound.evidence.inner,?_⟩
    rw [same]
    exact bound.evidence.outer
  refine ⟨.inl ⟨.browser delivery,by rw [prior]; exact List.mem_append_left _ mem⟩,
    ⟨delivery,bind _ _ signed mem⟩,?_⟩
  intro directory ok
  obtain ⟨secure,j,first,early,valid⟩ := WriterKey.secure directory ok audit.codec rc
  obtain ⟨_,_,whereAt,_⟩ := early.2
  exact ⟨secure,j,first,early,bind _ _ valid (by rw [whereAt]; simp)⟩

def Located (files : List Loaded) (table : Table) (logs : Sessions p) (d : PostedHistory.Policy n)
    (m : WriterAmounts.Model n) (ticks : Ticket → Option (SourceBatch.Tick n))
    (s : Ledger.State n) (xs : List (Step p n)) (before : List (Row n)) (row : Row n)
    (after : List (Row n)) :=
  ∃ l call r left right u v final a req site b image card,
    WriterReceipt.Receipt d s xs before row after l call r left right u v final a req ∧
    Charged logs d s xs l r final a.ticket req ∧
    (m.word a.ticket)[left.length]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
    image ∈ files ∧ card ∈ CodeC10Catalog.book ∧ card.owner = image.file.owner ∧
    CodeC10Coverage.Covered files table image card ∧
    Witness (fromModel d m ticks) a.ticket left.length card site b row.op ∧
    (∀ slot value, (slot,value) ∈ AssetOperands.fields row.op →
      ∀ f, CodeJournal.read (CodeScoped.isolate (fromModel d m ticks) a.ticket f)
        a.ticket left.length b slot = some value)

theorem locate (code : CodeC10Coverage.Verified files m.entries table)
    (functions : m.functions = AssetBindings.all) (audit : Reviewed d m ticks s xs)
    (seen : Audited logs (events xs)) (split : journal s xs = before ++ row :: after) :
    Located files table logs d m ticks s xs before row after := by
  obtain ⟨l,call,r,left,right,u,v,final,a,req,rc,early,site,late,b,cut,index,_,bound,
      image,mem,card,ok,owner,covered,_,w⟩ := CodeC10Receipt.locate code functions audit split
  have hit : (m.word a.ticket)[left.length]? = some site := by simp [cut,← index]
  refine ⟨l,call,r,left,right,u,v,final,a,req,site,b,image,card,rc,charged audit seen rc,hit,
    bound,mem,ok,owner,covered,w,?_⟩
  intro slot value used
  obtain ⟨_,_,_,read⟩ := CodeC10Receipt.argument w ok (List.getElem?_eq_some_iff.mp hit).choose
    used () (fun _ => ())
  exact read

def Static (files : List Loaded) (entries : List AssetAccess.Entry) (table : Table) :=
  ∀ {n : Nat} {p : Population} {xs : List (Step p n)} {d : PostedHistory.Policy n}
    {m : WriterAmounts.Model n} {ticks : Ticket → Option (SourceBatch.Tick n)}
    {s : Ledger.State n} {logs : Sessions p},
    m.entries = entries → m.functions = AssetBindings.all →
    Reviewed d m ticks s xs → Audited logs (events xs) →
    ∀ before row after, journal s xs = before ++ row :: after →
      Located files table logs d m ticks s xs before row after

theorem receipt (code : CodeC10Coverage.Verified files entries table) :
    Static files entries table := by
  intro n p xs d m ticks s logs eq functions audit seen before row after split
  subst entries
  exact locate code functions audit seen split

def Recorded (files : List Loaded) (table : Table) (r : Run n α) (logs : Sessions r.p)
    (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l call rest left right u v final a req site b e,
    WriterReceipt.Receipt r.d r.s r.xs before row after l call rest left right u v final a req ∧
    Charged logs r.d r.s r.xs l rest final a.ticket req ∧
    (r.m.word a.ticket)[left.length]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
    r.calls[before.length]? = some e ∧ Valid files e ∧
    CodeC10Coverage.Covered files table e.image e.card ∧
    Witness (fromModel r.d r.m r.ticks) a.ticket left.length e.card site b row.op ∧
    CodePublicFrame.Matches r.d.resolve row.op (service e) ∧
    (∀ slot value, (slot,value) ∈ AssetOperands.fields row.op →
      ∀ f, CodeJournal.read (CodeScoped.isolate (fromModel r.d r.m r.ticks) a.ticket f)
        a.ticket left.length b slot = some value) ∧
    ∀ (c : ResponseTokens.Codecs) k idle texts names,
      CodePublicLog.Normal names r.d.resolve (CodeC10Exposure.ops r) (r.calls.map service) →
      CodeC10Privacy.Checked c k idle texts names r.s r.xs ((r.calls.map service).map extra) = true →
      ∀ ch, let out := stream ch (r.calls.map observed)
            PrivateCoverage.Protected (r.p.secret a.ticket.key) out ∧
            PrivateRecordPrivacy.TextSafe (r.p.secret a.ticket.key) out

variable {r : Run n α} {names : Names n} {lit : Literals}

theorem record {sessions : Sessions r.p} (code : CodeC10Coverage.Verified files entries table)
    (h : Checked files entries names lit r) (seen : Audited sessions (events r.xs))
    (split : journal r.s r.xs = before ++ row :: after) :
    Recorded files table r sessions before row after := by
  obtain ⟨l,call,rest,left,right,u,v,final,a,req,site,b,_,card,rc,keys,hit,bound,_,ok,_,_,w,read⟩ :=
    receipt code h.entries h.functions h.audit seen before row after split
  have index : before.length < r.calls.length := by
    rw [h.capture.count,split,List.length_append,List.length_cons]; omega
  let e := r.calls[before.length]
  have same : r.calls[before.length]? = some e := List.getElem?_eq_some_iff.mpr ⟨index,rfl⟩
  have valid := h.valid e (List.mem_of_getElem? same)
  obtain ⟨mem,owner⟩ := CodeC10Entry.member.mp valid.record
  obtain ⟨name,ord,reads⟩ := h.capture.host _ _ _ _ split same _ _ _ _ _ _ _ _ _ _ rc _ _ hit bound
  have eq : e.card = card := CodeC10Catalog.key mem ok
    (Prod.ext (name.trans w.function.symm) (ord.trans w.ordinal.symm))
  subst card
  have pos : CodeC10Recording.Position (fromModel r.d r.m r.ticks) row e :=
    ⟨a.ticket,req,left.length,site,b,rc.identified,rc.request,rc.name,
      (List.getElem?_eq_some_iff.mp hit).choose,hit,bound,w,reads⟩
  refine ⟨l,call,rest,left,right,u,v,final,a,req,site,b,e,rc,keys,hit,bound,same,valid,
    CodeC10Coverage.inputs code valid.file mem owner,w,CodeC10Recording.matched code valid pos,read,?_⟩
  intro c k idle texts alt normal safe ch
  have protect := CodeC10Capture.protects code h.entries h.functions h.audit h.valid h.capture normal safe
  exact (protect.2.2 ch).2 _ (.inl keys.1)

def Captured (files : List Loaded) (entries : List AssetAccess.Entry) (table : Table) :=
  ∀ {n : Nat} {α : Type} {r : Run n α} {logs : Sessions r.p} {names : Names n} {lit : Literals},
    Checked files entries names lit r → Audited logs (events r.xs) →
    (∀ before row after, journal r.s r.xs = before ++ row :: after →
      Recorded files table r logs before row after) ∧
    CodePublicLog.reconstruct (reader r.d.resolve) r.s (r.calls.map service) = some (ledger r.s r.xs) ∧
    (Ledger.Backed r.s → Ledger.Backed (ledger r.s r.xs))

theorem captured (code : CodeC10Coverage.Verified files entries table) :
    Captured files entries table := by
  intro n α r logs names lit h seen
  have aligned := CodeC10Exposure.aligned code h
  have frames := CodeC10Recording.recorded code h.valid aligned
  refine ⟨fun _ _ _ split => record code h seen split,?_,
    fun start => AssetTrace.backed start (MultiSigner.invocations r.xs)⟩
  change CodePublicLog.reconstruct (reader (fromModel r.d r.m r.ticks).resolve) _ _ = _
  rw [CodePublicLog.reconstruct,CodePublicLog.recoverAll frames,Option.bind_some,CodePublicLog.posted]

end SoraSwap.CodeC10Custody
