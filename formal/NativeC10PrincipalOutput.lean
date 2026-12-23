/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10ReceiptOutput
import SoraSwap.CodeC10PrincipalIsolation

/-!
Bind an offline diagnostic capture to the exact paid receipt. Check every
interval across the operand/response boundary. Keep the private trace out
of the return value, including on failure.
-/
namespace SoraSwap.NativeC10PrincipalOutput
open CodeC10ChildTree (Choice Env)
open CodeC10ChildLaunch (Registry)
open NativeC10Controller (History)
open NativeC10Consent (Users Limits)
open CodeC10Policy (Loaded)
open NativeC10Registry (Context Capture)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Literals ops)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open NativeC10Package (Record)
open NativeC10JournalReceipt (Settled paths)
open CodeC10ArgumentBrowser (Seed)
open IdSyntax (Profile)

variable {n : Nat}

open NativeC10ChildReceipt (Transcript Source Equivalent)
open CodeC10DeliveryTree (Hint)
open CodeC10ChildIsolation (Parallel)
open CodeC10ReturnTree (Trace)
open CodeC10MemoryPort (Mirrors)

variable {env : Env} {profile : Profile} {fuel : Nat} {hints : List Hint} {ss : List Trace}

open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)

open NativeC10PriceReceipt (Priced)

open NativeC10HostReceipt (fromRows)

open CodeC10ChildJournal (Observation)
open CodeC10HostBuild (sample)
open CodeC10GuestDisclosure (Reads stream)
open CodeC10GuestJournal (windows Corresponds)
open CodeC10GuestLedger (settle)
open CodeC10GuestQueue (requests Settings Aligned)
open CodeC10GuestTree (Closed)
open CodeC10HostLimits (suffix)
open CodeC10PrincipalDisclosure (check Accepted)
open NativeC10ReceiptOutput (Plan render Released recorded)
open MultiSigner (ledger)

structure Audit where
  before : Reads
  after : Reads
  reads : Reads

def scan (profile : Profile) (chain : UInt16) (names : CodePublicFrame.Names n)
    (fuel : Nat) (ms : List Reading) (t : Transcript n) (s : State n)
    (query : Option Catalog) (fees : Pricing n) (plan : Plan n) (audit : Audit)
    (xs : List (Input n)) (a : Priced) : Option Bytes :=
  check names ⟨profile,chain⟩ (t.record xs) fuel a.1.1.1 a.1.1.2.children
    (ms.map Reading.policy) xs a.1.1.2.principals s query (production fees)
    plan.forms plan.credentials plan.idle plan.texts audit.before (plan.reads ++ audit.after)

def inspect (profile : Profile) (chain : UInt16) (names : CodePublicFrame.Names n)
    (fuel : Nat) (ms : List Reading) (t : Transcript n) (tr : View n) (s : State n)
    (query : Option Catalog) (fees : Pricing n) (plan : Plan n) (audit : Audit)
    (result : List (Input n) × Priced) : Option Bytes := do
  let raw ← render profile chain fuel t tr plan result
  let observed ← scan profile chain names fuel ms t s query fees plan audit result.1 result.2
  guard (audit.reads.all Prod.fst && decide (stream audit.reads = observed))
  return raw

def publish (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) (audit : Audit) : Option Bytes :=
  (fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr).bind
    (inspect profile chain names fuel ms t tr s query fees plan audit)

variable {rules : Rules} {ms : List Reading} {chain : UInt16} {t : Transcript n} {xs : List (Input n)}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {names : CodePublicFrame.Names n} {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {a : Priced} {plan : Plan n} {raw : Bytes}

variable {audit : Audit} {call : MultiSigner.Call n} {ticket : AssetIntent.Ticket}

theorem inspected :
    inspect profile chain names fuel ms t tr s query fees plan audit (xs,a) = some raw ↔
    render profile chain fuel t tr plan (xs,a) = some raw ∧
    scan profile chain names fuel ms t s query fees plan audit xs a = some (stream audit.reads) ∧
    ∀ f ∈ audit.reads, f.1 = true := by
  constructor
  · intro ok
    simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_,out,_,seen,_,full,rfl⟩ := ok
    unfold guard at full
    split at full <;> rename_i pass <;> try contradiction
    rw [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pass
    exact ⟨out,by rw [pass.2]; exact seen,pass.1⟩
  · rintro ⟨out,seen,full⟩
    simp [inspect,out,seen,guard,List.all_eq_true.mpr full]

theorem accepted :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw ↔
    ∃ xs a, fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      inspect profile chain names fuel ms t tr s query fees plan audit (xs,a) = some raw := by
  simp only [publish,Option.bind_eq_some_iff,Prod.exists]

theorem original (pass : publish profile e env codes ctx hist states i enc chain m protect
    limit strict d w query fees s names lit fuel choices hints ss rules ms t es tr plan audit = some raw) :
    NativeC10ReceiptOutput.publish profile e env codes ctx hist states i enc chain m protect
      limit strict d w query fees s names lit fuel choices hints ss rules ms t es tr plan = some raw := by
  obtain ⟨xs,a,checked,out⟩ := accepted.mp pass
  exact NativeC10ReceiptOutput.accepted.mpr ⟨xs,a,checked,(inspected.mp out).1⟩

theorem interrupted {f : Bool × Bytes} (failed : f ∈ audit.reads) (bad : f.1 = false) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro raw ok
  obtain ⟨_,_,_,out⟩ := accepted.mp ok
  exact Bool.noConfusion (bad.symm.trans ((inspected.mp out).2.2 _ failed))

/-- Rechunking the diagnostic is harmless. A successful review fixes its
    complete contents even when a second capture uses different reads. -/
theorem exactReads {more : Reads} (pass : publish profile e env codes ctx hist states i enc chain m
    protect limit strict d w query fees s names lit fuel choices hints ss rules ms t es tr plan audit =
    some raw) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan {audit with reads := more} = some raw ↔
    stream audit.reads = stream more ∧ ∀ f ∈ more, f.1 = true := by
  obtain ⟨xs,a,checked,out⟩ := accepted.mp pass
  obtain ⟨shown,seen,_⟩ := inspected.mp out
  constructor
  · intro ok
    obtain ⟨ys,b,next,other⟩ := accepted.mp ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (checked.symm.trans next))
    obtain ⟨_,got,full⟩ := inspected.mp other
    exact ⟨Option.some.inj (seen.symm.trans got),full⟩
  · rintro ⟨eq,done⟩
    rw [eq] at seen
    exact accepted.mpr ⟨_,_,checked,inspected.mpr ⟨shown,seen,done⟩⟩

structure Reconciled (r : Run n Word) (xs : List (Input n)) (a : Priced)
    (s : State n) (query : Option Catalog) (fees : Pricing n) (call : MultiSigner.Call n)
    (tr : View n) (ds : List (Settings n)) (q : State n) : Prop where
  payment : settle query fees call.inv.auth s r.s (windows a.1.1.2.principals) ds =
    some ⟨q,tr.host.gas,requests xs (ops r),ledger r.s r.xs⟩
  operations : ops r = call.inv.ops
  bank : Ledger.run call.inv.auth r.s call.inv.ops = some (ledger r.s r.xs)
  retained : suffix s q = tr.host.rows

theorem reconcile {us ds rows q charges}
    (ok : Accepted names ⟨profile,chain⟩ (t.record xs) fuel a.1.1.1 a.1.1.2.children
      (ms.map Reading.policy) xs a.1.1.2.principals s query (production fees)
      plan.forms plan.credentials plan.idle plan.texts audit.before (plan.reads ++ audit.after)
      (stream audit.reads) us ds rows q charges)
    (paid : Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr) :
    charges = tr.host.gas ∧ Reconciled (t.record xs) xs a s query (production fees) call tr ds q := by
  obtain ⟨out,hit,opsEq,bank,rowsEq,gas,_⟩ := paid
  rw [← ok.verified.payment] at hit
  have applied := hit
  rw [ok.admission,Option.map_eq_some_iff] at hit
  obtain ⟨v,ran,rfl⟩ := hit
  have opEq := ok.opsAt.symm.trans opsEq
  refine ⟨gas,?_,opEq,?_,rowsEq⟩
  · change charges = _ at gas
    change v = _ at bank
    rw [← gas,← bank]
    exact applied
  · rw [← opEq,← bank]
    exact ran

structure Bound (env : Env) (profile : Profile) (chain : UInt16) (names : CodePublicFrame.Names n)
    (fuel : Nat) (ms : List Reading) (t : Transcript n) (tr : View n) (s : State n)
    (query : Option Catalog) (fees : Pricing n) (plan : Plan n) (audit : Audit)
    (xs : List (Input n)) (a : Priced) (call : MultiSigner.Call n)
    (ticket : AssetIntent.Ticket) (raw : Bytes) : Prop where
  release : Released profile chain a.1.1 (t.record xs) tr plan ticket raw
  closed : Closed env.files env.bundle env.table a.1.1.1 a.1.1.2.children a.1.1.2.principals
  paired : Aligned Corresponds a.1.1.2.principals (xs.map Input.event)
  ready : CodeC10HostBatch.prepared t.d.resolve xs
  complete : ∀ f ∈ audit.reads, f.1 = true
  trace : ∃ us ds rows q,
    Accepted names ⟨profile,chain⟩ (t.record xs) fuel a.1.1.1 a.1.1.2.children
      (ms.map Reading.policy) xs a.1.1.2.principals s query (production fees)
      plan.forms plan.credentials plan.idle plan.texts audit.before (plan.reads ++ audit.after)
      (stream audit.reads) us ds rows q tr.host.gas ∧
    Reconciled (t.record xs) xs a s query (production fees) call tr ds q

theorem signer (bound : Bound env profile chain names fuel ms t tr s query fees plan audit xs a
    call ticket raw) {bs view part : Bytes} (hit : List.IsInfix bs (stream audit.reads))
    (seen : CurlRelease.Reading bs view) (cut : List.IsInfix part view) :
    PrivateCoverage.Protected (t.p.secret ticket.key) bs ∧
      ∀ word, SignerSpelling.Spelling (t.p.secret ticket.key) word → ¬List.IsInfix word part := by
  obtain ⟨_,_,_,_,ok,_⟩ := bound.trace
  have safe := (ok.privateBytes.intervals bs hit).1 _ (.inl bound.release.signer)
  exact ⟨safe.1,safe.2 _ _ seen cut⟩

theorem capture (bound : Bound env profile chain names fuel ms t tr s query fees plan audit xs a
    call ticket raw) :
    ∃ rows, CodeC10PrincipalNames.Named
      (CodeC10PrincipalValue.context profile chain t.d.resolve) names
      (requests xs call.inv.ops) rows ∧ rows.length = call.inv.ops.length ∧
      stream audit.reads = stream audit.before ++ rows.flatten.flatten ++ raw ++ stream audit.after := by
  obtain ⟨_,_,rows,_,ok,paid⟩ := bound.trace
  rw [← paid.operations]
  refine ⟨rows,ok.identities,ok.count,?_⟩
  have joined := ok.privateBytes.exact
  have reads : stream plan.reads = raw := bound.release.reads.2
  rw [CodeC10PrincipalDisclosure.joined,show stream (plan.reads ++ audit.after) =
      stream plan.reads ++ stream audit.after by simp [stream],reads,← List.append_assoc] at joined
  exact joined

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {audit : Audit} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw →
    ∃ xs a v cs rs log call approval req,
      fromRows profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr = some (xs,a) ∧
      NativeC10Privacy.observe m d w query (production fees) s xs = some tr ∧
      tr.outcome = some ⟨none,log⟩ ∧
      Record files codes bundle table messages ctx hist states i enc chain
        m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
        names lit cs rs log call approval req ∧
      Settled (t.record xs) xs a.1.1.2.principals s query (production fees) call tr ∧
      NativeC10HostReceipt.Origins files codes ctx hist states i enc w tr xs ∧
      NativeC10ArgumentReceipt.Issued profile chain e a.1.1.1 (t.record xs) tr call approval req ∧
      NativeC10Settlement.Settlement m w v (ledger t.s t.xs) call.inv.ops rs ∧
      Bound env profile chain names fuel ms t tr s query fees plan audit xs a call approval.ticket raw

theorem sound {files codes bundle table catalog messages}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (journal : CodeC10GuestJournal.Verified files bundle table)
    (cert : NativeC10HostReceipt.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,⟨⟨⟨j,out⟩,bills⟩,prices⟩,checked,result⟩ := accepted.mp pass
  obtain ⟨rendered,scanOK,all⟩ := inspected.mp result
  obtain ⟨tags,host⟩ := NativeC10HostReceipt.rows.mp checked
  have calls := (NativeC10HostReceipt.recovered.mp tags).1
  have eq : NativeC10HostReceipt.record t (xs.map sample) = recorded t es := by
    simp only [NativeC10HostReceipt.record,recorded,calls]
  rw [← eq] at src
  have proof := cert exactCatalog src valid initial prior aligned host
  obtain ⟨auth,built,_,_,_,_,_,_,_,_,_,closed,paired,_,_,_,_,
    v,cs,rs,log,call,approval,req,rec,_,settled,output,args,_,_,_,issued,os,found,posting⟩ := proof
  have ready := built.prepared
  obtain ⟨us,ds,rows,q,gs,proof⟩ := CodeC10PrincipalDisclosure.checked journal closed
    paired rec.checked rfl ready valid scanOK
  obtain ⟨gas,same⟩ := reconcile (a := (((j,out),bills),prices)) (plan := plan) (audit := audit)
    (ms := ms) (t := t) proof settled
  subst gs
  have eqOps := (Option.some.inj (found.symm.trans issued.2.1)).trans same.operations
  rw [eqOps] at posting
  refine ⟨_,_,v,cs,rs,log,call,approval,req,checked,
    NativeC10ReceiptOutput.observed coverage rec.checked valid checked,rec.receipt.native.visible,
    rec,settled,auth,issued,posting,
    NativeC10ReceiptOutput.released args output.1 rendered,closed,paired,ready,all,us,ds,rows,q,proof,same⟩

variable {catalog : List CodeC10Selectors.Row} {messages : List Bytes}

theorem mirrored (cert : Sound env.files codes env.bundle env.table catalog messages)
    (journal : CodeC10GuestJournal.Verified env.files env.bundle env.table)
    (exactCatalog : i.catalog = catalog) (src : Source env.bundle names lit (recorded t es))
    (valid : Valid change s.queued) (initial : w.consistent)
    (prior : Matches m t.s w.numeric.ledger) (aligned : NativePolicy.Aligned m t.s w)
    (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    Mirrors Eq (publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit)
      (publish profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan audit) := by
  intro raw ok
  obtain ⟨items,pair,hit,out⟩ := accepted.mp ok
  obtain ⟨us,other,_,_,_,_,_,_,_,found,_,_,rec,_,_,_,_,bound⟩ :=
    cert (resolve := env.resolve) exactCatalog src valid initial prior aligned ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (found.symm.trans hit))
  obtain ⟨stamps,pass⟩ := NativeC10HostReceipt.rows.mp hit
  obtain ⟨⟨ys,b⟩,done,eq⟩ := NativeC10HostReceipt.mirrored safe parallel _ pass
  obtain ⟨shown,scanned,full⟩ := inspected.mp out
  rw [NativeC10ReceiptOutput.sameRender eq] at shown
  have ids : us = ys := eq.1
  subst ys
  have rel : Equivalent _ b.1.1 := eq.2.1.1
  refine ⟨raw,accepted.mpr ⟨_,b,NativeC10HostReceipt.rows.mpr ⟨stamps,done⟩,
    inspected.mpr ⟨shown,?_,full⟩⟩,rfl⟩
  unfold scan at scanned ⊢
  rw [← rel.2.1,← CodeC10PrincipalIsolation.isolated rel.1 rel.2.2 journal bound.closed
    bound.paired rec.checked rfl bound.ready valid]
  exact scanned

theorem isolated (cert : Sound env.files codes env.bundle env.table catalog messages)
    (journal : CodeC10GuestJournal.Verified env.files env.bundle env.table)
    (exactCatalog : i.catalog = catalog) (src : Source env.bundle names lit (recorded t es))
    (valid : Valid change s.queued) (initial : w.consistent)
    (prior : Matches m t.s w.numeric.ledger) (aligned : NativePolicy.Aligned m t.s w)
    (safe : CodeC10ArgumentIsolation.Safe profile chain t.d.users e t.s t.xs mem)
    (parallel : Parallel choices others) :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit =
    publish profile {e with mem := mem} env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel others hints ss rules ms t es tr plan audit := by
  simpa using CodeC10GuestPrivacy.project (obs := id)
    (mirrored cert journal exactCatalog src valid initial prior aligned safe parallel)
    (mirrored cert journal exactCatalog src valid initial prior aligned safe.symm parallel.symm)
    (fun _ _ eq => eq)

end SoraSwap.NativeC10PrincipalOutput
