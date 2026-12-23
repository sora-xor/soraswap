/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalChain
import SoraSwap.FragmentSecrets
import SoraSwap.FragmentOutput

/-! Private review of a successful publication. Check the response policy
separately from the cross-channel credential policy. Request bodies and
payment operands are expected to contain some of the selected fields. -/
namespace SoraSwap.C10PrincipalPrivacy
open C10PrincipalChain (Tied)
open FragmentBudget (Present Assembled)
open FragmentOutput (views)
open NativeC10PrincipalOutput (Bound Audit)
open NativeC10ReceiptOutput (Plan)
open NativeC10ChildReceipt (Transcript)
open NativeC10PriceReceipt (Priced)
open NativeC10Privacy (View)
open SigningFiles (Bytes)
open CodeC10ChildTree (Env)
open CodeC10HostQueue (Input State Pricing)
open CodeC10GuestDisclosure (stream)
open CodeC10PriceDebit (Reading)
open IdSyntax (Profile)
open NativeScale (Layout)
open MultiSigner (events ledger)
open NativeC10Package (Record)
open NativeC10JournalReceipt (paths)
open NativeC10Settlement (Settlement)
open WriterCustody (Sessions Audited)
set_option Elab.async false

variable {n : Nat} {m : Layout n} {w v : NativeProgram.Store} {call : MultiSigner.Call n}
    {log : List Iroha.LedgerEvent} {rs : List NativeDirect.Row}
variable {env : Env} {profile : Profile} {chain : UInt16} {names : CodePublicFrame.Names n}
    {fuel : Nat} {ms : List Reading} {t : Transcript n} {tr : View n} {s : State n}
    {query : Option CodeC10Queue.Catalog} {fees : Pricing n} {plan : Plan n} {audit : Audit}
    {xs : List (Input n)} {a : Priced} {approval : AssetPermit.Approval n} {raw : Bytes}
    {codes : List Nat} {messages : List Bytes} {ctx : NativeC10Registry.Context}
    {hist : NativeC10Controller.History} {states : NativeC10Registry.Capture}
    {i : NativeC10Authority.Invocation} {enc : NativeOwnerRules.Encoding}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {lit : CodeC10Exposure.Literals}
    {cs : List NativeProgram.Call} {req : CanonicalRequest.Accepted}

structure Policy (t : Transcript n) where
  derive : CredentialBinding.Derive
  inputs : PrincipalAudit.Inputs t.p
  budget : Nat
  width : Nat
  releases : List Bytes
  extra : List Bytes

variable {policy : Policy t}

def selection (policy : Policy t) (plan : Plan n) : PrincipalPrivacy.Selection :=
  ⟨policy.derive,plan.forms,plan.credentials,plan.idle,plan.texts⟩

def bodies (t : Transcript n) :=
  (PostedHistory.posted t.s t.xs).filterMap fun b => b.tag.map fun x => x.2.body

/-- A missing codec result must refuse the entire review. -/
def native (plan : Plan n) (tr : View n) : Option (List Bytes) := do
  let out ← tr.outcome
  let rows ← tr.host.rows.mapM plan.codec.host.row
  let charges ← tr.host.gas.mapM plan.codec.host.quote
  let changes ← out.events.mapM plan.codec.event
  let status ← plan.codec.status out.error
  return rows ++ charges ++ changes ++ [status]

def payloads (t : Transcript n) :=
  (events t.xs).filterMap fun event => match event with
    | .send _ (.browser delivery) => some delivery.exchange.localPayload
    | _ => none

def channels (policy : Policy t) (tr : View n) (audit : Audit) (raw : Bytes) (encoded : List Bytes) :=
  views ([raw,stream audit.reads,CodeC10Privacy.stream .publication tr.host.packets,
    CodeC10Privacy.stream .frame tr.host.packets,CodeC10Privacy.stream .combined tr.host.packets] ++
    bodies t ++ payloads t ++ (events t.xs).flatMap (PrincipalPrivacy.outputs policy.inputs) ++
    encoded ++ policy.releases ++ policy.extra)

def check (profile : Profile) (chain : UInt16) (policy : Policy t) (tr : View n)
    (plan : Plan n) (audit : Audit) (fuel : Nat) (xs : List (Input n)) (a : Priced) (raw : Bytes) :=
  let sel := selection policy plan
  SharedCheck.accepted t.s t.xs && PrincipalPrivacy.accept sel policy.inputs (events t.xs) &&
    FragmentOutput.check profile chain plan.forms (t.record xs) a.1.1.2.children fuel
      plan.keys raw policy.releases policy.budget policy.width &&
    (native plan tr).any fun encoded =>
      FragmentSecrets.check sel (events t.xs) (channels policy tr audit raw encoded)
        policy.budget policy.width

def screen (profile : Profile) (chain : UInt16) (policy : Policy t) (tr : View n)
    (plan : Plan n) (audit : Audit) (fuel : Nat) (result : Option Bytes)
    (replay : Option (List (Input n) × Priced)) : Option Bytes := do
  let raw ← result
  let (xs,a) ← replay
  if check profile chain policy tr plan audit fuel xs a raw then some raw else none

theorem screened {result : Option Bytes} {replay : Option (List (Input n) × Priced)} :
    screen profile chain policy tr plan audit fuel result replay = some raw ↔
      result = some raw ∧ ∃ xs a, replay = some (xs,a) ∧
        check profile chain policy tr plan audit fuel xs a raw = true := by
  constructor
  · intro h
    simp only [screen,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨value,eq,⟨inputs,price⟩,hit,test⟩ := h
    split at test
    · cases Option.some.inj test
      exact ⟨eq,inputs,price,hit,by assumption⟩
    · contradiction
  · rintro ⟨rfl,inputs,price,rfl,ok⟩
    simp [screen,ok]

structure Safe (profile : Profile) (chain : UInt16) (policy : Policy t) (tr : View n)
    (plan : Plan n) (audit : Audit) (xs : List (Input n)) (a : Priced) (raw : Bytes)
    (approval : AssetPermit.Approval n) (req : CanonicalRequest.Accepted)
    (log : List Iroha.LedgerEvent) (encoded : List Bytes) : Prop where
  shared : SharedCheck.accepted t.s t.xs = true ∧ SharedSafety.Coherent (events t.xs)
  bound : PrincipalPrivacy.accept (selection policy plan) policy.inputs (events t.xs) = true
  signer : CredentialBinding.Uses (events t.xs) approval.ticket.key
  body : bodies t = [req.val.body]
  nativeData : ∃ rows charges changes status,
    tr.host.rows.mapM plan.codec.host.row = some rows ∧
    tr.host.gas.mapM plan.codec.host.quote = some charges ∧
    log.mapM plan.codec.event = some changes ∧ plan.codec.status none = some status ∧
    encoded = rows ++ charges ++ changes ++ [status]
  credentials : FragmentSecrets.Safe (selection policy plan) (events t.xs)
    (channels policy tr audit raw encoded) policy.budget policy.width
  arguments : FragmentOutput.Safe profile chain plan.forms a.1.1.1 (t.record xs)
    a.1.1.2.children approval.ticket plan.keys raw policy.releases policy.budget policy.width

theorem safe
    (record : Record env.files codes env.bundle env.table messages ctx hist states i enc chain
      m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
      names lit cs rs log call approval req)
    (bound : Bound env profile chain names fuel ms t tr s query fees plan audit xs a call
      approval.ticket raw)
    (out : tr.outcome = some ⟨none,log⟩)
    (pass : check profile chain policy tr plan audit fuel xs a raw = true) :
    ∃ encoded, Safe profile chain policy tr plan audit xs a raw approval req log encoded := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at pass
  obtain ⟨⟨⟨clear,base⟩,fields⟩,encoded,ok,guarded⟩ := pass
  obtain ⟨_,_,_,_,_,_,args⟩ := bound.release.stream
  have coherent := CredentialBinding.coherent (PrincipalPrivacy.screened.mp
    (PrincipalPrivacy.accepted.mp base).1).1
  refine ⟨encoded,⟨clear,coherent⟩,base,bound.release.signer,?_,?_,FragmentSecrets.check_iff.mp guarded,
    FragmentOutput.safe args fields⟩
  · have one : PostedHistory.posted t.s t.xs = [PostedHistory.batch call] :=
      record.piece.postedOnce
    simp [bodies,one,PostedHistory.batch,record.receipt.browser.identified]
  · simp only [native,out,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨rows,first,charges,second,changes,third,status,last,rfl⟩ := ok
    exact ⟨rows,charges,changes,status,first,second,third,last,rfl⟩

variable {encoded : List Bytes}

theorem Safe.request (h : Safe profile chain policy tr plan audit xs a raw approval req log encoded) :
    req.val.body ∈ channels policy tr audit raw encoded ∧
    OutputEscapes.decode req.val.body ∈ channels policy tr audit raw encoded := by
  apply FragmentOutput.includes
  simp [h.body]

theorem transaction {j : Nat} {delivery : BrowserSubmission.Delivery (t.p.context j)}
    (seen : SignerTimeline.Event.send j (.browser delivery) ∈ events t.xs) :
    delivery.exchange.localPayload ∈ channels policy tr audit raw encoded ∧
    OutputEscapes.decode delivery.exchange.localPayload ∈ channels policy tr audit raw encoded := by
  have included : delivery.exchange.localPayload ∈ payloads t :=
    List.mem_filterMap.mpr ⟨_,seen,rfl⟩
  apply FragmentOutput.includes
  simp [included]

theorem Safe.key (h : Safe profile chain policy tr plan audit xs a raw approval req log encoded) :
    FragmentWindows.Safe (channels policy tr audit raw encoded) policy.budget policy.width
      (t.p.secret approval.ticket.key).val :=
  h.credentials.signer _ (.inl h.signer)

theorem Safe.reassembly (h : Safe profile chain policy tr plan audit xs a raw approval req log encoded)
    {pieces : List Bytes} (count : pieces.length ≤ policy.budget)
    (source : ∀ part ∈ pieces, part ≠ [] ∧ Present (channels policy tr audit raw encoded) part)
    (sub : List.IsInfix pieces.flatten (t.p.secret approval.ticket.key).val) :
    pieces.flatten.length < min policy.width (t.p.secret approval.ticket.key).val.length := by
  apply Nat.lt_of_not_ge
  exact fun ge => h.key.2.2.2 _ sub ge (FragmentBudget.pieces_iff.mpr ⟨pieces,count,rfl,source⟩)

theorem Safe.text (h : Safe profile chain policy tr plan audit xs a raw approval req log encoded)
    {text word : String} (hit : text ∈ plan.texts) (ne : word ≠ "")
    (form : PrincipalPrivacy.Form (selection policy plan) text word) :
    FragmentWindows.Safe (channels policy tr audit raw encoded) policy.budget policy.width
      (ClientEcho.utf8 word) :=
  h.credentials.sensitive text hit word ne form

variable {sessions : Sessions t.p}

theorem operands {us : List CodeC10PrincipalTree.Visit} {rows : List (List Bytes)}
    (read : us.mapM CodeC10PrincipalPackets.read = some rows)
    (joined : stream audit.reads = stream audit.before ++ rows.flatten.flatten ++ raw ++ stream audit.after)
    {u : CodeC10PrincipalTree.Visit} {bs : List Bytes} {value : Bytes}
    (hit : u ∈ us) (bytes : CodeC10PrincipalPackets.read u = some bs)
    (mem : value ∈ bs) :
    Present (channels policy tr audit raw encoded) value := by
  refine ⟨stream audit.reads,(FragmentOutput.includes (by simp)).1,?_⟩
  have seen : bs ∈ rows := by
    clear joined
    induction us generalizing rows with
    | nil => contradiction
    | cons v tail ih =>
      rw [List.mapM_cons] at read
      obtain ⟨head,h,next⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨rest,r,eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      rcases List.mem_cons.mp hit with rfl | later
      · cases Option.some.inj (bytes.symm.trans h)
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih r later)
  obtain ⟨left,right,cut⟩ := List.append_of_mem (List.mem_flatten.mpr ⟨bs,seen,mem⟩)
  rw [joined,cut]
  exact ⟨stream audit.before ++ left.flatten,right.flatten ++ raw ++ stream audit.after,
    by simp [List.append_assoc]⟩

theorem Safe.collected
    (h : Safe profile chain policy tr plan audit xs a raw approval req log encoded)
    (link : Tied env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
      call log audit raw sessions fuel a approval req)
    {us : List CodeC10PrincipalTree.Visit} {u : CodeC10PrincipalTree.Visit}
    {bs : List Bytes} {value part : Bytes}
    (all : CodeC10PrincipalTree.collect fuel a.1.1.1 a.1.1.2.children = some us)
    (hit : u ∈ us) (bytes : CodeC10PrincipalPackets.read u = some bs)
    (mem : value ∈ bs) (sub : List.IsInfix part value) :
    Present (channels policy tr audit raw encoded) part ∧
    SeedEcho.Safe (t.p.secret approval.ticket.key) part := by
  obtain ⟨other,rows,order,read,_,joined,_⟩ := link
  cases Option.some.inj (all.symm.trans order)
  have found := (operands (policy := policy) (tr := tr) (encoded := encoded)
    read joined hit bytes mem).infix sub
  refine ⟨found,h.credentials.stream _ (.inl h.signer) ?_⟩
  by_cases empty : part = []
  · rw [empty]; exact .empty
  exact ((FragmentBudget.one empty).mpr found).mono (by exact List.Subset.refl _) h.credentials.budget

open CodeC10PriceSchedule (production)
open CodeC10ChildTree (Choice)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open CodeC10HostQueue (change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Literals)
open CodeC10ArgumentBrowser (Seed)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)
open NativeC10PrincipalReceipt (Rules)
open NativeC10JournalReceipt (Settled)
open NativeC10ChildReceipt (Source)
open NativeC10HostReceipt (fromRows)
open NativeC10ReceiptOutput (recorded)
open NativeC10PrincipalOutput (publish)
open CodeC10ChildJournal (Observation)

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : NativeProgram.Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {audit : Audit} {raw : Bytes}
    {sessions : Sessions t.p} {policy : Policy t},
    let env : Env := ⟨files,bundle,table,resolve⟩
    Audited sessions (events t.xs) →
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    NativeScale.Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    screen profile chain policy tr plan audit fuel
      (publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit)
      (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
        names lit fuel choices hints ss rules ms t es tr) = some raw →
    ∃ xs a v cs rs log call approval req encoded,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      NativeC10ArgumentReceipt.Issued profile chain e a.1.1.1 (t.record xs) tr call approval req ∧
      NativeC10Settlement.Settlement m w v (ledger t.s t.xs) call.inv.ops rs ∧
      Bound env profile chain names fuel ms t tr s query fees plan audit xs a call approval.ticket raw ∧
      Tied env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
        call log audit raw sessions fuel a approval req ∧
      Safe profile chain policy tr plan audit xs a raw approval req log encoded

theorem sound {files codes bundle table catalog messages}
    (cert : C10PrincipalChain.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw sessions policy env
    seen exactCatalog src valid initial prior aligned pass
  obtain ⟨ok,ys,b,replay,guarded⟩ := screened.mp pass
  have evidence := guarded
  simp only [check,Bool.and_eq_true] at evidence
  obtain ⟨⟨⟨clear,base⟩,_⟩,_⟩ := evidence
  have coherent := CredentialBinding.coherent (PrincipalPrivacy.screened.mp
    (PrincipalPrivacy.accepted.mp base).1).1
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,indices⟩ :=
    cert seen coherent clear exactCatalog src valid initial prior aligned ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rows.symm.trans replay))
  obtain ⟨encoded,privacy⟩ := safe rec proof shown guarded
  exact ⟨_,_,v,cs,rs,log,call,approval,req,encoded,rows,shown,rec,paid,origins,issued,settled,proof,
    indices,privacy⟩

theorem published : Sound compiled registryCodes bundle targetCalls selectors signingBytes :=
  sound C10PrincipalChain.published

end SoraSwap.C10PrincipalPrivacy

open Lean in
run_elab do
  for name in #[
      `SoraSwap.C10PrincipalPrivacy.screened,
      `SoraSwap.C10PrincipalPrivacy.safe,
      `SoraSwap.C10PrincipalPrivacy.Safe.request,
      `SoraSwap.C10PrincipalPrivacy.transaction,
      `SoraSwap.C10PrincipalPrivacy.Safe.key,
      `SoraSwap.C10PrincipalPrivacy.Safe.reassembly,
      `SoraSwap.C10PrincipalPrivacy.Safe.text,
      `SoraSwap.C10PrincipalPrivacy.operands,
      `SoraSwap.C10PrincipalPrivacy.Safe.collected,
      `SoraSwap.C10PrincipalPrivacy.sound,
      `SoraSwap.C10PrincipalPrivacy.published] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

