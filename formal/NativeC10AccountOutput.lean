/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PrincipalPosition

/-!
A stricter offline release rule for responses which should not echo
any account operand. Use the authenticated operation order to derive
the account list. The auditor still sees the operands and the native
ledger still records the events.
-/
namespace SoraSwap.NativeC10AccountOutput
set_option autoImplicit false
open NativeC10PrincipalPosition (Packet Indexed)
open NativeC10PrincipalOutput (Audit)
open NativeC10ReceiptOutput (Plan recorded)
open NativeC10ChildReceipt (Transcript)
open CodeC10PrincipalPackets (values)
open CodeC10HostQueue (Input)
open CodeC10Exposure (ops)
open CodeC10IntervalOutput (Hidden)
open CodeC10ArgumentOutput (clear representations)
open CodeC10Intervals (starts)
open CodePublicFrame (Names)
open ClientEcho (utf8)
open IdSyntax (Profile)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open Ledger (Op)

variable {n : Nat}

def accounts (o : Op n) : List (Fin n) :=
  match o.action with
  | .registerOnce => []
  | .mint to _ => [to]
  | .burn src _ => [src]
  | .transfer src dst _ => [src,dst]

def patterns (c : Codecs) (name : String) (bs : Bytes) :=
  bs :: representations c (.account name) (IdentifierFrame.envelope (.account bs))

def check (p : Profile) (chain : UInt16) (names : Names n) (c : Codecs)
    (os : List (Op n)) (raw : Bytes) :=
  (os.flatMap accounts).all fun who =>
    let name := names.account who
    match Identifier.read p chain .account name with
    | some (.account bs) => starts (clear (patterns c name bs)) raw
    | _ => false

def Protected (p : Profile) (chain : UInt16) (names : Names n) (c : Codecs)
    (os : List (Op n)) (raw : Bytes) :=
  ∀ o ∈ os, ∀ who ∈ accounts o, ∃ bs,
    Identifier.Valid p (.account bs) ∧
    names.account who = Identifier.text chain (.account bs) ∧
    Hidden (patterns c (names.account who) bs) raw

variable {p : Profile} {chain : UInt16} {names : Names n} {c : Codecs}
    {os : List (Op n)} {raw : Bytes} {o : Op n} {who : Fin n} {bs : Bytes}

theorem checked : check p chain names c os raw = true ↔ Protected p chain names c os raw := by
  rw [check,List.all_eq_true]
  constructor
  · intro ok o hit who mem
    have one := ok who (List.mem_flatMap.mpr ⟨o,hit,mem⟩)
    dsimp only at one
    split at one <;> try contradiction
    rename_i bs seen
    obtain ⟨valid,_,name⟩ := Identifier.exact.mp seen
    exact ⟨bs,valid,name.symm,CodeC10IntervalOutput.hidden.mp one⟩
  · intro ok who mem
    obtain ⟨o,hit,inside⟩ := List.mem_flatMap.mp mem
    obtain ⟨bs,valid,name,safe⟩ := ok o hit who inside
    have known : Identifier.read p chain .account (names.account who) = some (.account bs) :=
      Identifier.exact.mpr ⟨valid,rfl,name.symm⟩
    simp only [known]
    exact CodeC10IntervalOutput.hidden.mpr safe

theorem covered (ok : Protected p chain names c os raw) (hit : o ∈ os) (mem : who ∈ accounts o)
    (valid : Identifier.Valid p (.account bs))
    (name : names.account who = Identifier.text chain (.account bs)) :
    Hidden (patterns c (names.account who) bs) raw := by
  obtain ⟨other,correct,eq,safe⟩ := ok o hit who mem
  have one : Identifier.read p chain .account (names.account who) = some (.account bs) :=
    Identifier.exact.mpr ⟨valid,rfl,name.symm⟩
  have two : Identifier.read p chain .account (names.account who) = some (.account other) :=
    Identifier.exact.mpr ⟨correct,rfl,eq.symm⟩
  cases Option.some.inj (one.symm.trans two)
  exact safe

theorem excluded (ok : Protected p chain names c os raw) (hit : o ∈ os)
    (mem : who ∈ accounts o) {s : String} (nonempty : s ≠ "")
    (form : s = names.account who ∨ s = c.jsonEscape (names.account who) ∨
      s = c.urlQuote (names.account who) ∨ s = c.base64 (names.account who))
    {part view piece : Bytes} (cut : List.IsInfix part raw) (seen : CurlRelease.Reading part view)
    (sub : List.IsInfix piece view) : ¬List.IsInfix (utf8 s) piece := by
  obtain ⟨_,_,_,safe⟩ := ok o hit who mem
  exact safe _ (List.mem_cons_of_mem _ (CodeC10ArgumentOutput.covers
    (v := .account (names.account who)) nonempty form)) part cut _ piece seen sub

theorem rejected (hit : o ∈ os) (mem : who ∈ accounts o)
    (valid : Identifier.Valid p (.account bs))
    (name : names.account who = Identifier.text chain (.account bs))
    {needle part view : Bytes} (pattern : needle ∈ patterns c (names.account who) bs)
    (cut : List.IsInfix part raw) (seen : CurlRelease.Reading part view)
    (echo : List.IsInfix needle view) : check p chain names c os raw = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  exact covered (checked.mp pass) hit mem valid name _ pattern part cut view view seen (by simp) echo

open CodeC10HostFrame (Request Value)

theorem participant {r : Request n} {vs : List (Value n)}
    (atValues : values r = some vs) :
    Value.account who ∈ vs ↔ who ∈ accounts r.op := by
  unfold values at atValues
  unfold accounts
  cases kind : r.op.action <;> simp only [kind] at atValues ⊢
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp atValues
    simp
  all_goals
    cases Option.some.inj atValues
    simp

variable {t : Transcript n} {xs : List (Input n)} {call : MultiSigner.Call n}
    {us : List CodeC10PrincipalTree.Visit} {rows : List (List Bytes)} {j : Nat}

/-- No packet substitution. Recover the wire from the corresponding
    operation and field, then exclude that wire and its account payload
    from every response interval. -/
theorem operand (ok : Protected p chain names c call.inv.ops raw)
    (hit : call.inv.ops[j]? = some o)
    (packet : Packet p chain names t xs call us rows j o)
    (mem : who ∈ accounts o) :
    ∃ row, ∃ (k : Nat) (bs : Bytes), rows[j]? = some row ∧
      row[k]? = some (IdentifierFrame.envelope (.account bs)) ∧
      Identifier.Valid p (.account bs) ∧ names.account who = Identifier.text chain (.account bs) ∧
      Hidden (patterns c (names.account who) bs) raw := by
  obtain ⟨r,u,state,vs,row,_,eq,_,_,_,seen,found,_,spell,named⟩ := packet
  have has := (participant (who := who) seen).mpr (by rw [eq]; exact mem)
  obtain ⟨k,atValue⟩ := List.mem_iff_getElem?.mp has
  have len : k < row.length := by
    rw [(CodeC10PrincipalPackets.exact spell).2.1]
    exact (List.getElem?_eq_some_iff.mp atValue).choose
  have atByte := List.getElem?_eq_getElem len
  obtain ⟨bs,valid,wire,_,name⟩ := named k _ _ atValue atByte
  exact ⟨row,k,bs,found,atByte.trans (congrArg some wire),valid,name,
    covered ok (List.mem_iff_getElem?.mpr ⟨j,hit⟩) mem valid name⟩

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
open CodeC10ChildIsolation (Parallel)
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

def publish (profile : Profile) (e : Seed) (env : Env) (codes : List Nat)
    (ctx : Context) (hist : History) (states : Capture) (i : Invocation) (enc : Encoding)
    (chain : UInt16) (m : Layout n) (protect : Users) (limit : Limits) (strict : Bool)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (fuel : Nat) (choices : List Choice)
    (hints : List Hint) (ss : List Trace) (rules : Rules) (ms : List Reading)
    (t : Transcript n) (es : List Observation) (tr : View n) (plan : Plan n) (audit : Audit) : Option Bytes :=
  (NativeC10PrincipalOutput.publish profile e env codes ctx hist states i enc chain m protect
    limit strict d w query fees s names lit fuel choices hints ss rules ms t es tr plan audit).filter
      (check profile chain names plan.forms (ops (recorded t es)))

variable {rules : Rules} {ms : List Reading}
variable {e : Seed} {codes : List Nat}
    {ctx : Context} {hist : History} {states : Capture} {i : Invocation} {enc : Encoding}
    {m : Layout n} {protect : Users} {limit : Limits} {strict : Bool}
    {d : Domains} {w : Store} {query : Option Catalog} {fees : Pricing n} {s : State n}
    {lit : Literals} {choices others : List Choice}
    {tr : View n} {mem : CodeC10Region.Memory}
variable {es : List Observation} {plan : Plan n}

variable {audit : Audit} {profile : Profile} {env : Env} {fuel : Nat} {hints : List Hint} {ss : List Trace}

theorem accepted :
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
      names lit fuel choices hints ss rules ms t es tr plan audit = some raw ↔
    NativeC10PrincipalOutput.publish profile e env codes ctx hist states i enc chain m protect
      limit strict d w query fees s names lit fuel choices hints ss rules ms t es tr plan audit = some raw ∧
    Protected profile chain names plan.forms (ops (recorded t es)) raw := by
  rw [publish,Option.filter_eq_some_iff,checked]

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
    publish profile e env codes ctx hist states i enc chain m protect limit strict d w query fees s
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
        call log audit raw

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10PrincipalPosition.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨original,hidden⟩ := accepted.mp pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,index⟩ :=
    cert exactCatalog src valid initial prior aligned original
  obtain ⟨_,_,_,_,_,eq⟩ := proof.trace
  have opsEq : ops (recorded t es) = call.inv.ops := eq.operations
  rw [opsEq] at hidden
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,hidden,index⟩

variable {catalog : List CodeC10Selectors.Row} {messages : List Bytes}

theorem isolated (cert : NativeC10PrincipalOutput.Sound env.files codes env.bundle env.table catalog messages)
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
  unfold publish
  rw [NativeC10PrincipalOutput.isolated cert journal exactCatalog src valid initial prior aligned safe parallel]

end SoraSwap.NativeC10AccountOutput
