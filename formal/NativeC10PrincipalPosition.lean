/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10PrincipalOutput
import SoraSwap.RetainedEvent

/-!
One ordinal for the signed operation, operand buffers, projected queue
instruction, charge, and native principal event. Native maintenance
events remain in the complete log and do not consume an ordinal.
-/
namespace SoraSwap.NativeC10PrincipalPosition
open NativeC10PrincipalOutput (Bound Audit)
open NativeC10ReceiptOutput (Plan)
open NativeC10ChildReceipt (Transcript)
open NativeC10PriceReceipt (Priced)
open NativeC10Privacy (View)
open NativeC10Settlement (Settlement tagged)
open NativePosting (Tagged selected full)
open NativeScale (Layout)
open CodeC10ChildTree (Env)
open CodeC10HostQueue (Input State Pricing Effect project)
open CodeC10GuestQueue (requests)
open CodeC10PrincipalTree (Visit Live)
open CodeC10PrincipalPackets (read slots Spells values)
open CodeC10PrincipalValue (context)
open CodeC10PrincipalNames (Matches)
open CodeC10PriceDebit (Reading)
open CodeC10PriceSchedule (production)
open CodeC10Exposure (ops)
open CodeC10GuestDisclosure (stream)
open CodeC10HostLimits (suffix)
open MultiSigner (ledger journal)
open IdSyntax (Profile)
open SigningFiles (Bytes)

variable {n : Nat} {m : Layout n} {rs : List NativeDirect.Row}
    {w v : NativeProgram.Store} {call : MultiSigner.Call n}
    {bank : Ledger.State n} {o : Ledger.Op n} {j : Nat}
    {log : List Iroha.LedgerEvent}

structure Posted (m : Layout n) (rs : List NativeDirect.Row) (log : List Iroha.LedgerEvent)
    (j : Nat) (o : Ledger.Op n) (pre post : List Tagged) : Prop where
  ranked : RetainedEvent.At Prod.fst (tagged rs) j pre (true,m.event o) post
  trace : log = full pre ++ m.event o :: full post

theorem posted (paid : Settlement m w v bank call.inv.ops rs)
    (seen : log = NativeEffects.trace (NativeDirect.segments rs))
    (hit : call.inv.ops[j]? = some o) :
    ∃ pre post, Posted m rs log j o pre post := by
  have eq : (selected (tagged rs))[j]? = some (m.event o) := by
    rw [paid.ordered,List.getElem?_map,hit]
    rfl
  rw [selected,List.getElem?_map] at eq
  obtain ⟨⟨flag,e⟩,found,eventEq⟩ := Option.map_eq_some_iff.mp eq
  obtain ⟨pre,post,atPos⟩ := RetainedEvent.locate.mp found
  have live : flag = true := atPos.live
  have same : e = m.event o := eventEq
  subst flag e
  refine ⟨pre,post,atPos,?_⟩
  rw [seen,← NativePosting.full_mark]
  change full (tagged rs) = _
  rw [atPos.cut,full,List.map_append]
  rfl

theorem unique {a b c d : List Tagged}
    (left : Posted m rs log j o a b) (right : Posted m rs log j o c d) :
    a = c ∧ b = d := by
  have eq := left.ranked.unique right.ranked
  exact ⟨eq.1,eq.2.2⟩

theorem order {a b c d : List Tagged} {k : Nat} {p : Ledger.Op n}
    (left : Posted m rs log j o a b) (right : Posted m rs log k p c d) :
    a.length < c.length ↔ j < k :=
  left.ranked.order right.ranked

theorem feeAt {rows : List (Effect n)} {gs : List Nat} {fees : Pricing n} {e : Effect n}
    (seen : rows.mapM (fun x => fees.gas x.instruction) = some gs)
    (hit : rows[j]? = some e) : ∃ g, gs[j]? = some g ∧ fees.gas e.instruction = some g := by
  induction rows generalizing gs j with
  | nil => simp at hit
  | cons row rows ih =>
    rw [List.mapM_cons] at seen
    obtain ⟨g,h,next⟩ := Option.bind_eq_some_iff.mp seen
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    cases j with
    | zero =>
      cases Option.some.inj hit
      exact ⟨g,rfl,h⟩
    | succ j => exact ih (j := j) rest hit

open NativeC10Package (Record)
open NativeC10JournalReceipt (paths)
open NativeC10Registry (observe)
open NativeC10Payment (configured)
open CodeC10GuestDirect (emitted)
open CodeC10HostFrame (Request)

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

/-- The operand row belongs to the actual service cut. Each decoded
    field uses the reviewed identity spelling at that same position. -/
def Packet (profile : Profile) (chain : UInt16) (names : CodePublicFrame.Names n) (t : Transcript n)
    (xs : List (Input n)) (call : MultiSigner.Call n) (us : List Visit)
    (rows : List (List Bytes)) (j : Nat) (o : Ledger.Op n) :=
  let c := context profile chain t.d.resolve
  ∃ r u state vs row,
    (requests xs call.inv.ops)[j]? = some r ∧ r.op = o ∧
    us[j]? = some u ∧ Live u ∧ CodeC10DeliveryPacket.state u.guest u.event.cut = some state ∧
    values r = some vs ∧ rows[j]? = some row ∧ read u = some row ∧
    Spells c u state (slots u) vs row ∧
    ∀ (k : Nat) val bs, vs[k]? = some val → row[k]? = some bs → Matches c names bs val

def Dispatch (env : Env) (codes : List Nat) (ctx : NativeC10Registry.Context)
    (hist : NativeC10Controller.History) (states : NativeC10Registry.Capture)
    (i : NativeC10Authority.Invocation) (enc : NativeOwnerRules.Encoding) (chain : UInt16)
    (m : Layout n) (d : NativeC10Routing.Domains) (w : NativeProgram.Store) (t : Transcript n)
    (xs : List (Input n)) (tr : View n) (cs : List NativeProgram.Call) (rs : List NativeDirect.Row)
    (fees : Pricing n) (j : Nat) (o : Ledger.Op n) :=
  let registry := observe env.files codes (configured env.files codes ctx enc hist) enc states
  ∃ before row after event e g pre c native x y,
    journal t.s t.xs = before ++ row :: after ∧ before.length = j ∧ row.op = o ∧
    (xs.map Input.event)[j]? = some event ∧ tr.host.rows[j]? = some e ∧
    project e.instruction = some o ∧ tr.host.gas[j]? = some g ∧
    (production fees).gas e.instruction = some g ∧
    cs[j]? = some c ∧ rs[j]? = some native ∧
    NativeC10Journal.Position i registry enc chain m d w (t.record xs)
      before row after event e pre c native x y

theorem splitAt {α : Type} {all l r : List α} {x : α}
    (cut : all = l ++ x :: r) (len : l.length = j) : all[j]? = some x := by
  rw [cut,← len,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

def Indexed (env : Env) (codes : List Nat) (ctx : NativeC10Registry.Context)
    (hist : NativeC10Controller.History) (states : NativeC10Registry.Capture)
    (i : NativeC10Authority.Invocation) (enc : NativeOwnerRules.Encoding) (profile : Profile)
    (chain : UInt16) (m : Layout n) (d : NativeC10Routing.Domains) (w : NativeProgram.Store)
    (t : Transcript n) (xs : List (Input n)) (tr : View n) (cs : List NativeProgram.Call)
    (rs : List NativeDirect.Row) (fees : Pricing n) (names : CodePublicFrame.Names n)
    (call : MultiSigner.Call n) (log : List Iroha.LedgerEvent) (audit : Audit) (raw : Bytes) :=
    ∃ us rows, us.mapM read = some rows ∧ rows.length = call.inv.ops.length ∧
      stream audit.reads = stream audit.before ++ rows.flatten.flatten ++ raw ++ stream audit.after ∧
      us.length = rows.length ∧ tr.host.rows.length = rows.length ∧ tr.host.gas.length = rows.length ∧
      (selected (tagged rs)).length = rows.length ∧
      ∀ (j : Nat) o, call.inv.ops[j]? = some o →
        Packet profile chain names t xs call us rows j o ∧
        Dispatch env codes ctx hist states i enc chain m d w t xs tr cs rs fees j o ∧
        ∃ pre post, Posted m rs log j o pre post

theorem indexed
    (record : Record env.files codes env.bundle env.table messages ctx hist states i enc chain
      m protect limit strict d w v (t.record xs) xs tr (paths a.1.1.2.principals)
      names lit cs rs log call approval req)
    (paid : Settlement m w v (ledger t.s t.xs) call.inv.ops rs)
    (bound : Bound env profile chain names fuel ms t tr s query fees plan audit xs a call
      approval.ticket raw) :
    Indexed env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
      call log audit raw := by
  obtain ⟨us,ds,rows,q,ok,same⟩ := bound.trace
  have joined := ok.privateBytes.exact
  have reads : stream plan.reads = raw := bound.release.reads.2
  rw [CodeC10PrincipalDisclosure.joined,show stream (plan.reads ++ audit.after) =
      stream plan.reads ++ stream audit.after by simp [stream],reads,← List.append_assoc] at joined
  have emittedEq : tr.host.rows = emitted ds (requests xs (ops (t.record xs))) := by
    rw [← same.retained,suffix,ok.receipt.retained,List.drop_left]
  have len := ok.count.trans (congrArg List.length same.operations)
  obtain ⟨reqLen,dsLen,gasLen⟩ := ok.receipt.count
  have events := ok.capture.requests.trans reqLen
  refine ⟨us,rows,ok.capture.all,len,joined,ok.capture.visits.symm,?_,gasLen.trans events.symm,?_,?_⟩
  · rw [emittedEq,emitted,List.length_zipWith,dsLen,reqLen,Nat.min_self,events]
  · rw [paid.ordered,List.length_map,len]
  intro j o hit
  refine ⟨?_,?_,posted paid record.receipt.native.recorded hit⟩
  · have op : ((requests xs (ops (t.record xs))).map Request.op)[j]? = some o := by
      rw [ok.opsAt,same.operations,hit]
    rw [List.getElem?_map] at op
    obtain ⟨r,seen,eq⟩ := Option.map_eq_some_iff.mp op
    obtain ⟨u,_,b,vs,row,cu,_,cr,live,state,_,_,valuesAt,bytes,spell⟩ := ok.capture.indexed j r seen
    exact ⟨r,u,b,vs,row,by rw [← same.operations]; exact seen,eq,cu,live,state,valuesAt,cr,bytes,
      spell,ok.identities j r vs row seen valuesAt cr⟩
  · have op : ((journal t.s t.xs).map MultiSigner.Row.op)[j]? = some o := by
      change (ops (t.record xs))[j]? = _
      rw [same.operations,hit]
    rw [List.getElem?_map] at op
    obtain ⟨row,seen,eq⟩ := Option.map_eq_some_iff.mp op
    obtain ⟨before,_,after,cut,len,got⟩ := NativeC10Journal.locate (List.getElem?_eq_some_iff.mp seen).choose
    cases Option.some.inj (got.symm.trans seen)
    obtain ⟨event,e,l,r,pre,c,post,early,native,late,x,y,found,_,retain,first,calls,natives,
      second,step⟩ := record.receipt.native.atRow before row after cut
    rw [len] at found first second
    have host := splitAt retain first
    have priced := ok.receipt.prices
    rw [← emittedEq] at priced
    obtain ⟨g,amount,charge⟩ := feeAt priced host
    exact ⟨before,row,after,event,e,g,pre,c,native,x,y,cut,len,eq,found,host,
      step.operation.1.trans (congrArg some eq),amount,charge,splitAt calls (step.order.trans len),
      splitAt natives second,step⟩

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
      Indexed env codes ctx hist states i enc profile chain m d w t xs tr cs rs fees names
        call log audit raw

theorem sound {files codes bundle table catalog messages}
    (cert : NativeC10PrincipalOutput.Sound files codes bundle table catalog messages) :
    Sound files codes bundle table catalog messages := by
  intro n ctx hist states i enc chain m protect limit strict d w query fees s names lit
    profile e resolve fuel choices hints t tr ss rules ms es plan audit raw env
    exactCatalog src valid initial prior aligned pass
  obtain ⟨xs,a,v,cs,rs,log,call,approval,req,rows,_,shown,rec,paid,origins,issued,settled,proof⟩ :=
    cert exactCatalog src valid initial prior aligned pass
  exact ⟨xs,a,v,cs,rs,log,call,approval,req,rows,shown,rec,paid,origins,issued,settled,proof,
    indexed rec settled proof⟩

end SoraSwap.NativeC10PrincipalPosition
