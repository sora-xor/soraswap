/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10AccountOutput
import NativeC10Stream

/-!
An account can straddle several independently approved responses.
Apply every row's account, credential and argument policies to the
whole captured response sequence. Each row uses its own directory,
operation list and network.
-/
namespace SoraSwap.NativeC10AccountStream
set_option autoImplicit false
open NativeC10Stream (Row)
open NativeC10AccountOutput (Protected check)
open NativeC10PrincipalPosition (Indexed)
open NativeC10PrincipalOutput (Audit)
open NativeC10ReceiptOutput (Plan recorded)
open NativeC10ChildReceipt (Transcript)
open NativeC10PriceReceipt (Priced)
open CodeC10GuestDisclosure (Reads stream)
open CodeC10HostQueue (Input)
open CodeC10Exposure (ops)
open CodePublicFrame (Names)
open IdSyntax (Profile)
open SigningFiles (Bytes)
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
open NativeC10Privacy (View)
open NativeProgram (Store)
open CodeC10HostQueue (State Pricing)
open CodeC10ChildTree (Env)
open CodeC10DeliveryTree (Hint)
open CodeC10ReturnTree (Trace)
open NativeC10PrincipalReceipt (Rules)
open CodeC10PriceSchedule (production)
open CodeC10PriceDebit (Reading)
open NativeC10JournalReceipt (Settled)
open NativeC10ChildReceipt (Source)
open NativeC10HostReceipt (fromRows)
open NativeC10JournalReceipt (paths)
open NativeC10Package (Record)
open NativeScale (Layout Matches)
open MultiSigner (ledger)
open NativeC10PrincipalOutput (Bound)
open CodeC10ChildJournal (Observation)


structure Entry where
  row : Row
  names : Names row.n

def inspect (x : Entry) (raw : Bytes) :=
  check x.row.codec.profile x.row.codec.network x.names x.row.policy.forms (ops x.row.run) raw

def verify (rows : List Entry) (reads : Reads) : Option Bytes := do
  let raw ← NativeC10Stream.publish (rows.map Entry.row)
  guard (reads.all Prod.fst && decide (stream reads = raw))
  guard (rows.all fun x => inspect x raw)
  return raw

variable {rows : List Entry} {reads : Reads} {raw : Bytes}

theorem verified :
    verify rows reads = some raw ↔
    NativeC10Stream.publish (rows.map Entry.row) = some raw ∧
    (∀ f ∈ reads, f.1 = true) ∧ stream reads = raw ∧
    ∀ x ∈ rows, Protected x.row.codec.profile x.row.codec.network x.names
      x.row.policy.forms (ops x.row.run) raw := by
  constructor
  · intro pass
    simp only [verify,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at pass
    obtain ⟨_,ok,_,complete,_,tested,rfl⟩ := pass
    unfold guard at complete tested
    split at complete <;> rename_i copied <;> try contradiction
    split at tested <;> rename_i all <;> try contradiction
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at copied
    exact ⟨ok,copied.1,copied.2,fun x mem =>
      NativeC10AccountOutput.checked.mp (List.all_eq_true.mp all x mem)⟩
  · rintro ⟨ok,complete,eq,checked⟩
    have all : (rows.all fun x => inspect x raw) = true := by
      exact List.all_eq_true.mpr fun x mem => NativeC10AccountOutput.checked.mpr (checked x mem)
    simp only [verify,ok,Option.bind_eq_bind,Option.bind_some,eq,List.all_eq_true.mpr complete]
    simp [guard,-List.all_eq_true,all]

theorem readback (pass : verify rows reads = some raw) :
    raw = rows.flatMap (fun x => x.row.bytes) ∧
    (∀ x ∈ rows, ∀ f ∈ x.row.policy.reads, f.1 = true) ∧
    stream (rows.flatMap fun x => x.row.policy.reads) = stream reads := by
  obtain ⟨base,_,eq,_⟩ := verified.mp pass
  obtain ⟨all,seen⟩ := NativeC10Stream.readback base
  have joined := (NativeC10Stream.approved.mp base).1
  simp only [List.flatMap_map] at seen joined
  exact ⟨joined,fun x mem => all _ (List.mem_map_of_mem mem),seen.trans eq.symm⟩

variable {n : Nat}

def entry (p : Profile) (chain : UInt16) (names : Names n) (fuel : Nat)
    (t : Transcript n) (xs : List (Input n)) (a : Priced) (plan : Plan n)
    (part : Bytes) (hub : Option CodeC10HubTransition.Evidence) : Entry :=
  ⟨⟨n,⟨p,chain⟩,a.1.1,t.record xs,plan,fuel,hub,part⟩,names⟩

/-- A single successful review gives a stream of length one when no
    special hub storage proof is required. -/
theorem singleton {p : Profile} {chain : UInt16} {names : Names n} {fuel : Nat}
    {t : Transcript n} {tr : View n} {xs : List (Input n)} {a : Priced} {plan : Plan n}
    (shown : NativeC10ReceiptOutput.render p chain fuel t tr plan (xs,a) = some raw)
    (checked : Protected p chain names plan.forms (ops (t.record xs)) raw)
    (plain : ∀ ticket vs, CodeC10IntervalOutput.signed (t.record xs) = some (ticket,vs) →
      ticket.contract ≠ "n3x.n3x_hub" ∨ (N3xIntent.route ticket.root).isSome = false) :
    verify [entry p chain names fuel t xs a plan raw none] plan.reads = some raw := by
  obtain ⟨_,_,_,_,released,full,read⟩ := NativeC10ReceiptOutput.rendered.mp shown
  obtain ⟨ticket,vs,fields,children,_,signed,found,gather,_,_,credentials,hidden⟩ :=
    CodeC10IntervalOutput.accepted.mp released
  refine verified.mpr ⟨NativeC10Stream.approved.mpr ⟨?_,?_⟩,full,read,?_⟩
  · simp [entry]
  · intro x hit
    simp only [List.map_cons,List.map_nil,List.mem_singleton] at hit
    subst x
    have matchesRead : NativeC10ReceiptOutput.matchesRead plan raw = true := by
      simp [NativeC10ReceiptOutput.matchesRead,List.all_eq_true.mpr full,read]
    simp only [entry,NativeC10Stream.inspect,matchesRead,credentials,signed,Option.any_some,
      found,gather,CodeC10IntervalOutput.hidden.mpr hidden,Bool.true_and]
    rcases plain ticket vs signed with away | away <;> simp [away]
  · intro x hit
    cases List.mem_singleton.mp hit
    exact checked

/-- A receipt can be embedded at any position, with any number of
    neighboring responses. The bound is for the resulting entire stream. -/
def Safe (p : Profile) (chain : UInt16) (names : Names n) (fuel : Nat)
    (t : Transcript n) (xs : List (Input n)) (a : Priced) (plan : Plan n)
    (part : Bytes) (call : MultiSigner.Call n) (ticket : AssetIntent.Ticket) :=
  ∀ rows reads raw hub,
    let x := entry p chain names fuel t xs a plan part hub
    x ∈ rows → verify rows reads = some raw →
    Protected p chain names plan.forms call.inv.ops raw ∧
    NativeC10Stream.Protected x.row ticket raw ∧
    ∀ bs view piece, List.IsInfix bs raw → CurlRelease.Reading bs view → List.IsInfix piece view →
      PrivateCoverage.Protected (t.p.secret ticket.key) bs ∧
      (∀ word, SignerSpelling.Spelling (t.p.secret ticket.key) word → ¬List.IsInfix word piece) ∧
      ∀ user pwd, plan.credentials.login = some (user,pwd) → pwd ≠ "" →
        ¬List.IsInfix (ClientEcho.utf8 pwd) piece

theorem safe {env : Env} {p : Profile} {chain : UInt16} {names : Names n}
    {fuel : Nat} {ms : List Reading} {t : Transcript n} {tr : View n} {s : State n}
    {query : Option Catalog} {fees : Pricing n} {plan : Plan n} {audit : Audit}
    {xs : List (Input n)} {a : Priced} {call : MultiSigner.Call n} {ticket : AssetIntent.Ticket}
    (bound : Bound env p chain names fuel ms t tr s query fees plan audit xs a call ticket raw) :
    Safe p chain names fuel t xs a plan raw call ticket := by
  intro rows reads bytes hub x mem pass
  obtain ⟨full,_,_,hidden⟩ := verified.mp pass
  have receipt : NativeC10Stream.Receipt x.row tr ticket := bound.release
  have secured := NativeC10Stream.protectedStream full (List.mem_map_of_mem mem) receipt
  obtain ⟨_,_,_,_,_,same⟩ := bound.trace
  rw [← same.operations]
  exact ⟨hidden x mem,secured,fun _ _ _ cut seen part =>
    NativeC10Stream.signerFor secured receipt cut seen part⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (catalog : List CodeC10Selectors.Row) (messages : List Bytes) :=
  ∀ {n : Nat} {ctx : Context} {hist : History} {states : Capture} {i : Invocation}
    {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users} {limit : Limits}
    {strict : Bool} {d : Domains} {w : NativeProgram.Store} {query : Option Catalog} {fees : Pricing n}
    {s : State n} {names : CodePublicFrame.Names n} {lit : Literals}
    {profile : Profile} {e : Seed} {resolve : Registry} {fuel : Nat} {choices : List Choice} {hints : List Hint}
    {t : Transcript n} {tr : View n} {ss : List Trace} {rules : Rules} {ms : List Reading}
    {es : List Observation} {plan : Plan n} {audit : Audit} {raw : Bytes},
    let env : Env := ⟨files,bundle,table,resolve⟩
    i.catalog = catalog → Source bundle names lit (recorded t es) →
    Valid change s.queued → w.consistent →
    NativeScale.Matches m t.s w.numeric.ledger → NativePolicy.Aligned m t.s w →
    NativeC10AccountOutput.publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw →
    ∃ xs a v cs rs log call approval req,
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
      Protected profile chain names plan.forms call.inv.ops raw ∧
      Indexed env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
        call log audit raw ∧
      Safe profile chain names fuel t xs a plan raw call approval.ticket

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10AccountOutput.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,hidden,index⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,
    hidden,index,safe proof⟩

end SoraSwap.NativeC10AccountStream
