/- SPDX-License-Identifier: Apache-2.0 -/
import NativeStatementReader
import SoraSwap.PathPayments
import SoraSwap.SiteRecovery

/-!
Link a retained native payment to the position in the quoted batch,
using the same request, delivery, image, ticket and operand binding.
-/
namespace SoraSwap.NativePathPayment
open NativeSeries (Block Settings steps)
open NativePortfolio (Plan)
open NativeCompact (Record)
open SignerTimeline (Population)
open NativePrivateRelease (Inspection)
open PrivateHistory (Observation)
open MultiSigner (ledger)
open AssetAccess (Entry)
open AssetPath (Rule kinds)
open AssetIntent (Ticket)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)
open NativeControlReceipt (Sourced)
open NativeImageSeries (environment)
open NativeImageSigning (Bound First)
open NativeControl (ticks)
open NativePhysicalTrace (relevant)
open Iroha (LedgerEvent)
open PathPayments (fills legs)
open NativeStatementReader (Review Ready replies Result)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {os : List Record} {plans : List (Plan n)}
  {xs : List (Observation p)} {a : Inspection} {plan : ImageCatalog.Plan}
  {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot}
  {pre post : List LedgerEvent} {e : LedgerEvent} {i : Nat}
  {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

def RoutedLeg (env : SourceBatch.Inputs n) (t : Ticket) (ops : List (Ledger.Op n))
    (offset : Nat) (op : Ledger.Op n) :=
  ∃ state path fill, env.tick t = some state ∧
    TwammIndexed.prepare state.state (state.manager.now t) = .ready path ∧ path.ops = ops ∧
    ops.length = 4 * (fills path.entries).length ∧
    offset / 4 < (fills path.entries).length ∧ (fills path.entries).length ≤ 64 ∧
    (fills path.entries)[offset / 4]? = some fill ∧
    (legs state.manager.host fill)[offset % 4]? = some op

theorem route {env : SourceBatch.Inputs n} {t : Ticket} {ops : List (Ledger.Op n)}
    (tick : PathPayments.Tick env t ops) (atIndex : ops[i]? = some op) :
    RoutedLeg env t ops i op := by
  obtain ⟨state,path,read,_,_,_,ready,same,size,limit,loc,_⟩ := tick
  rw [loc] at atIndex
  obtain ⟨fill,inside,leg⟩ := Option.bind_eq_some_iff.mp atIndex
  exact ⟨state,path,fill,read,ready,same,size,List.getElem?_eq_some_iff.mp inside |>.choose,
    limit,inside,leg⟩

def Payment (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection)
    (i : Nat) (pre : List LedgerEvent) (e : LedgerEvent) (root : Entry)
    (op : Ledger.Op n) (u v : Ledger.State n) : Prop :=
  ∃ left b right l call r first last finish k req j delivery sig t vs binding,
    let env := environment entries table fs ticks (ledger s (steps left)) b
    bs = left ++ b :: right ∧ steps bs = l ++ .invoke call :: r ∧
    call.inv.entry = root ∧ call.inv.ops = first ++ op :: last ∧
    (PostedLeg.log s l).length + first.length = i ∧ d.layout.event op = e ∧
    OperationDelta.At call.inv.auth (ledger s l) first op last finish u v ∧
    call.tag = some (k,req) ∧ First bs l k req j delivery ∧
    NativeSignerSource.Protected d plans s bs xs a pre e l r k req j delivery ∧
    BrowserSubmission.Bound delivery sig ∧ RequestDigests.Verified delivery.sent sig ∧
    PayloadBinding.Certificate d.chain delivery t vs sig ∧
    NativeOperation.PrincipalKeys d.layout b.scope.resolve t first.length binding op e ∧
    Bound (p := p) plan files reports ports x store env call k req j delivery t binding ∧
    SiteRecovery.Evidence env k req.val call.inv.ops t ∧
    root.name = t.signature.root ∧
    PathCounts.permits root.name (kinds call.inv.ops) = true ∧
    (root.name = AmountRoute.root → RoutedLeg env t call.inv.ops first.length op) ∧
    ∀ route : SwapIntent.Route, root.name = route.name → PathPayments.Swap env t call.inv.ops route

theorem payment (counts : PathCounts.Checked entries table)
    (sites : SiteRecovery.Checked entries table fs)
    (source : Sourced plan files reports ports entries table fs x store d plans s bs xs a os
      i pre e post root op u v) :
    Payment plan files reports ports entries table fs x store d plans s bs xs a
      i pre e root op u v := by
  obtain ⟨left,b,right,head,tail,l,call,r,first,last,finish,k,req,j,delivery,sig,approval,vs,line,site,
    binding,front,back,o,z,split,_,_,loc,entry,_,_,_,pair,rank,delta,tag,early,hidden,browser,
    digest,payload,_,keys,bound,_⟩ := source
  have ops : call.inv.ops = first ++ op :: last := pair.paid.2.2
  refine ⟨left,b,right,l,call,r,first,last,finish,k,req,j,delivery,sig,approval.ticket,vs,binding,
    split,loc,entry,ops,rank,pair.event,delta,tag,early,hidden,browser,digest,payload,keys,bound,?_⟩
  obtain ⟨rule,instanceRow,spec,file,choice,bytes,named,predicted,_⟩ := bound
  have src := predicted.source
  have allowed := (counts.exact (ops := kinds call.inv.ops) (r := rule) src.parsed.found).mp
    ((AssetPath.accepts_iff ..).mpr ⟨_,src.parsed.runs,src.order.symm⟩)
  have rootEq : root.name = rule.entry.name := (congrArg AssetAccess.Entry.name entry.symm).trans named
  have name := rootEq.trans src.parsed.name
  refine ⟨sites _ rfl rfl rfl _ _ _ _ _ src,name,rootEq.symm ▸ allowed,?_,?_⟩
  · intro tick
    have size := (PathCounts.permits_iff.mp allowed).1
    rw [kinds,List.length_map,src.parsed.name] at size
    have atIndex : call.inv.ops[first.length]? = some op := by
      rw [ops,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
    exact route (PathPayments.tick (name.symm.trans tick) size src.parsed.priced) atIndex
  intro swap selected
  exact PathPayments.swap swap (name.symm.trans selected) src.parsed.priced

/-- At every returned amount row, bind the event offset back to the signed
    batch. The criterion applies to credits as well as positive debits. -/
def Checked (plan : ImageCatalog.Plan) (files : List Image) (reports : List Report)
    (ports : List Port) (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (v : Review p n) (z : NativeProgram.Store) (db : StatePoint.Store),
    Ready v z db → ∀ book used l r tail ys,
    (replies plan files entries table fs v book used (l ++ r :: tail))[l.length]? =
      some (some ys) ↔
    ∃ t os b, Result plan files reports ports entries table fs v z db book used l r tail t os b ys ∧
    ∀ i item, ys[i]? = some item ↔
      ∃ pre e post root op before after left right,
        NativeWalletLine.Line table fs v.settings v.plans b v.initial v.opening v.series
          z os v.observations i item pre e post root op before after left right ∧
        Payment plan files reports ports entries table fs (ImageData.snapshot v.capture)
          v.store v.settings v.plans v.initial v.series v.observations v.inspection
          (pre.filter relevant).length pre e root op before after ∧
        NativeRecalculation.Calculated table v.settings fs v.initial v.series
          (pre.filter relevant).length root op before after e ∧
        Sourced plan files reports ports entries table fs (ImageData.snapshot v.capture)
          v.store v.settings v.plans v.initial v.series v.observations v.inspection os
          (pre.filter relevant).length pre e post root op before after

theorem verified (counts : PathCounts.Checked entries table)
    (sites : SiteRecovery.Checked entries table fs)
    (reader : NativeStatementReader.Checked plan files reports ports entries table fs) :
    Checked plan files reports ports entries table fs := by
  intro n p v z db ready book used l r tail ys
  rw [reader v z db ready]
  constructor
  · rintro ⟨t,os,b,result⟩
    refine ⟨t,os,b,result,?_⟩
    intro i item
    constructor
    · intro atRow
      obtain ⟨pre,event,post,root,op,before,after,left,right,line,source,priced⟩ :=
        (result.paid.rows i item).mp atRow
      exact ⟨pre,event,post,root,op,before,after,left,right,line,payment counts sites source,priced,source⟩
    rintro ⟨pre,event,post,root,op,before,after,left,right,line,_,priced,source⟩
    exact (result.paid.rows i item).mpr
      ⟨pre,event,post,root,op,before,after,left,right,line,source,priced⟩
  rintro ⟨t,os,b,result,_⟩
  exact ⟨t,os,b,result⟩

end SoraSwap.NativePathPayment
