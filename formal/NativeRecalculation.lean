/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSignedOperations
import NativeProductScope
import SoraSwap.AmountPrivacy

/-! A stronger release check for histories requiring a product replay
    of every payment. Preserve the existing signed receipt and every
    opening balance. Exclude hub-only isolation of unrelated payments. -/
namespace SoraSwap.NativeRecalculation

open EdPublic (derive)
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection)
open NativeCredentialPrivacy (history unpack pack)
open NativeProductScope (Local strict)
open InlineEnrollment (Provided)
open SignerTimeline (Population)
open MultiSigner (Step Call ledger)
open PostedHistory (posted batch)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s t : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {l r : List (Step p n)} {x : Call n}

def scope : Ledger.State n → List (Block p n) → Bool
  | _, [] => true
  | s, b :: rest => strict b.scope.window (posted s b.steps) && scope (ledger s b.steps) rest

/-- Bind the scale used for every compiled line to this venue's numeric
    specification, including definitions whose optional scale is absent. -/
def priced (d : Settings n) (bs : List (Block p n)) :=
  bs.all fun b => b.scope.approvals.all fun approval =>
    (AssetPermit.compile b.scope.network b.scope.users AssetSignatures.all
      b.scope.resolve approval).all fun ops =>
        ops.all fun op => decide (b.scope.resolve.storage.scale op.asset = d.layout.scale op.asset)

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) :=
  if scope s bs && priced d bs then NativeRequest.release table fs d plans s w bs xs a else none

theorem release_iff :
    release table fs d plans s w bs xs a = some os ↔
    scope s bs = true ∧ priced d bs = true ∧ NativeRequest.release table fs d plans s w bs xs a = some os := by
  simp [release,and_assoc]

/-- Only names in hub intervals affect the additional decision. In
    particular it does not inspect approval arguments, tags or keys. -/
def hubCalls : Ledger.State n → List (Block p n) → List String
  | _, [] => []
  | s, b :: rest =>
    let later := hubCalls (ledger s b.steps) rest
    match b.scope.window with
    | .hub .. => (posted s b.steps).map PostedHistory.Batch.name ++ later
    | _ => later

theorem scope_eq :
    scope s bs = (hubCalls s bs).all (fun name => (N3xIntent.route name).isSome) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [scope,hubCalls,ih]
    cases b.scope.window <;>
      simp [strict,NativeProductScope.localName,List.all_map,List.all_eq_true,Function.comp_def]

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs d plans s w bs xs a = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativeRequest.recovered seen codec (release_iff.mp ok).2.2

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {c : Settings m} {more : List (Plan m)} {initial : Ledger.State m} {u : Store}
    {cs : List (Block q m)} {ys : List (Observation q)} {b : Inspection}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked derive cs ys) :
    let x := release table fs d plans s w bs xs a
    let y := release tbl gs c more initial u cs ys b
    x = y ↔ x.isSome = y.isSome ∧
      (x.isSome = true → history d s w bs = history c initial u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

theorem interval {prior later : List (Block p n)} {b : Block p n}
    (passed : scope s bs = true) (cut : bs = prior ++ b :: later) :
    strict b.scope.window (posted (ledger s (steps prior)) b.steps) = true := by
  subst bs
  induction prior generalizing s with
  | nil => exact (Bool.and_eq_true_iff.mp passed).1
  | cons first rest ih =>
    have link : steps (first :: rest) = first.steps ++ steps rest := by simp [steps]
    rw [link,SharedSeries.ledger_append]
    exact ih (Bool.and_eq_true_iff.mp passed).2

/-- A global call occurrence selects the interval containing that
    occurrence, including when several identical calls were posted. -/
theorem splitCall (atCall : steps bs = l ++ .invoke x :: r) :
    ∃ prior b later left right, bs = prior ++ b :: later ∧
      b.steps = left ++ .invoke x :: right ∧ l = steps prior ++ left ∧ r = right ++ steps later := by
  induction bs generalizing l with
  | nil => simp [steps] at atCall
  | cons b bs ih =>
    change b.steps ++ steps bs = l ++ .invoke x :: r at atCall
    rcases List.append_eq_append_iff.mp atCall with ⟨rest,eq,tail⟩ | ⟨rest,eq,tail⟩
    · obtain ⟨prior,c,later,left,right,cut,loc,one,two⟩ := ih tail
      exact ⟨b :: prior,c,later,left,right,by rw [cut]; rfl,loc,by simp [eq,one,steps],two⟩
    · cases rest with
      | nil =>
        obtain ⟨prior,c,later,left,right,cut,loc,one,two⟩ :=
          ih (l := []) (by simpa using tail.symm)
        exact ⟨b :: prior,c,later,left,right,by rw [cut]; rfl,loc,by
          rw [List.append_nil] at eq
          simp only [steps,List.flatMap_cons,List.append_assoc] at one ⊢
          rw [eq,← one,List.append_nil],two⟩
      | cons y ys =>
        obtain ⟨rfl,more⟩ := List.cons.inj tail
        exact ⟨[],b,bs,l,ys,rfl,eq,rfl,more⟩

def Replayed (s : Ledger.State n) (bs : List (Block p n)) (l : List (Step p n))
    (x : Call n) (t : Ledger.State n) (r : List (Step p n)) : Prop :=
  ∃ prior b later left right, bs = prior ++ b :: later ∧
    b.steps = left ++ .invoke x :: right ∧ l = steps prior ++ left ∧ r = right ++ steps later ∧
    let opening := ledger s (steps prior)
    Local ⟨b.scope.network,b.scope.users,b.scope.resolve,NativeSeriesProof.approvals opening b⟩
      b.scope.window opening left x t right

theorem replayed (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (passed : scope s bs = true) (atCall : steps bs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t)
    (active : x.inv.ops ≠ []) : Replayed s bs l x t r := by
  obtain ⟨prior,b,later,left,right,cut,loc,one,two⟩ := splitCall atCall
  have verified := report.requests.payment.signed.payment.signed
  obtain ⟨wallet,mem⟩ := List.exists_mem_of_ne_nil plans
    verified.payment.history.credentials.portfolio.nonempty
  obtain ⟨_,series⟩ := (verified.audits wallet mem).series
  obtain ⟨_,_,_,_,_,_,part,_⟩ := NativeSeriesProof.cut series.intervals cut
  rw [one,SharedSeries.ledger_append] at ran
  exact ⟨prior,b,later,left,right,cut,loc,one,two,
    NativeProductScope.localReplay part.product (interval passed cut) loc ran active⟩

def At (s : Ledger.State n) (bs : List (Block p n)) (i : Nat) (root : Entry)
    (op : Ledger.Op n) (u v : Ledger.State n) : Prop :=
  ∃ l x r first last t, steps bs = l ++ .invoke x :: r ∧ x.inv.entry = root ∧
    x.inv.ops = first ++ op :: last ∧ (batch x).ops[first.length]? = some op ∧
    (PostedLeg.log s l).length + first.length = i ∧
    OperationDelta.At x.inv.auth (ledger s l) first op last t u v ∧ Replayed s bs l x t r

theorem atReceipt {i : Nat} {pre post : List LedgerEvent} {e : LedgerEvent}
    {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (passed : scope s bs = true)
    (receipt : NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v) :
    At s bs i root op u v := by
  obtain ⟨l,x,r,first,last,t,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,loc,entry,ops,rank,delta,_⟩ :=
    receipt.signed
  have ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t := by
    rw [ops]
    exact OperationDelta.run_iff.mpr ⟨u,v,delta⟩
  have active : x.inv.ops ≠ [] := by simp [ops]
  exact ⟨l,x,r,first,last,t,loc,entry,ops,ApprovalSites.index ops rfl,
    rank.trans receipt.event.rank,delta,replayed report passed loc ran active⟩

def quantity : LedgerEvent → Nat
  | .move _ _ q | .mint _ q | .burn _ q => q
  | _ => 0

def Calculated (table : List Rule) (d : Settings n) (fs : List AssetBinding.Function)
    (s : Ledger.State n) (bs : List (Block p n)) (rank : Nat)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) (e : LedgerEvent) : Prop :=
  ∃ prior b later l x r first last t k req a vs line site binding,
    bs = prior ++ b :: later ∧ steps bs = l ++ .invoke x :: r ∧ x.inv.entry = root ∧
    x.inv.ops = first ++ op :: last ∧ (PostedLeg.log s l).length + first.length = rank ∧
    OperationDelta.At x.inv.auth (ledger s l) first op last t u v ∧ Replayed s bs l x t r ∧
    x.tag = some (k,req) ∧ a ∈ b.scope.approvals ∧
    ApprovalSites.Checked table fs b.scope.word b.scope.network b.scope.users
      AssetSignatures.all b.scope.resolve (NativeSeriesProof.approvals (ledger s (steps prior)) b)
      k req.val a vs x.inv.ops ∧
    a.ticket.signature.root = root.name ∧
    let i := first.length
    ApprovalSites.Line fs b.scope.word b.scope.resolve (b.scope.users k).account
      a vs i line site binding op ∧
    b.scope.resolve.storage.scale op.asset = d.layout.scale op.asset ∧
    quantity e = LedgerScale.amount op.action ∧
    (∀ f r, AmountRead.select binding = some (f,r) →
      AmountRead.Evidence b.scope.resolve a.ticket f r i (quantity e)) ∧
    (∀ f r, AmountFormula.select binding = some (f,r) →
      AmountFormula.compute (AmountFormula.inputs b.scope.resolve a.ticket i op.asset) r =
        some (quantity e)) ∧
    (∀ f r, AmountLocal.select binding = some (f,r) →
      AmountLocal.compute (AmountFormula.inputs b.scope.resolve a.ticket i op.asset) r =
        some (quantity e)) ∧
    (root.name = AmountRoute.root →
      AmountRoute.Cycles (AmountRoute.labels fs (b.scope.word a.ticket)) x.inv.ops)

theorem calculated {i : Nat} {pre post : List LedgerEvent} {e : LedgerEvent}
    {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (passed : scope s bs = true) (scales : priced d bs = true)
    (receipt : NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v) :
    Calculated table d fs s bs i root op u v e := by
  obtain ⟨l,x,r,first,last,t,k,req,_,_,_,prior,b,later,app,vs,line,site,binding,
    cut,_,loc,entry,ops,rank,delta,tag,_,inBook,checked,atLine,name,_⟩ := receipt.signed
  have ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t := by
    rw [ops]
    exact OperationDelta.run_iff.mpr ⟨u,v,delta⟩
  have mem : b ∈ bs := by rw [cut]; simp
  have ready := List.all_eq_true.mp (List.all_eq_true.mp scales _ mem) _ inBook
  have compiled := AssetPermit.compile_iff.mpr ⟨checked.issued.valid,checked.issued.issued⟩
  rw [compiled,Option.all_some] at ready
  have pos : op ∈ x.inv.ops := by rw [ops]; simp
  have scale := of_decide_eq_true (List.all_eq_true.mp ready _ pos)
  have native : quantity e = LedgerScale.amount op.action := by
    rw [← receipt.native]
    cases op with | mk asset action => cases action <;> rfl
  refine ⟨prior,b,later,l,x,r,first,last,t,k,req,app,vs,line,site,binding,cut,loc,entry,
    ops,rank.trans receipt.event.rank,delta,replayed report passed loc ran (by simp [ops]),
    tag,inBook,checked,name,atLine,scale,native,?_,?_,?_,?_⟩
  · intro f r selected
    rw [native]
    exact AmountRead.evaluate_evidence (atLine.amount.mapped f r selected).2
  · intro f r selected
    rw [native]
    exact (AmountFormula.evaluated (atLine.amount.formula f r selected)).2.2.1
  · intro f r selected
    rw [native]
    exact (AmountLocal.evaluated (atLine.amount.product f r selected)).2.2.1
  · intro tick
    exact checked.cycles (name.trans tick)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  signed : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a
  all : ∀ l x r t, steps bs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    Replayed s bs l x t r
  every : ∀ i pre e post, RetainedEvent.At relevant (events os) i pre e post →
    ∃ root op u v, NativeOperation.Receipt table fs d plans s bs xs os i pre e post root op u v ∧
      At s bs i root op u v ∧ Calculated table d fs s bs i root op u v e

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    release table fs d plans s w bs xs a = some os →
    Report entries table fs d plans s w bs z os xs a

theorem verified (prior : NativeSignedOperations.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a linked given codec initial safe runs ok
  obtain ⟨passed,scales,record⟩ := release_iff.mp ok
  have report := prior d plans s w bs z os xs a linked given codec initial safe runs record
  refine ⟨report,fun _ _ _ _ loc ran active => replayed report passed loc ran active,?_⟩
  intro i pre e post pos
  obtain ⟨root,op,u,v,receipt⟩ := report.physical i pre e post pos
  exact ⟨root,op,u,v,receipt,atReceipt report passed receipt,calculated report passed scales receipt⟩

end SoraSwap.NativeRecalculation

/-! Changing the operation-indexed observations for unrelated requests or
    positions cannot affect the complete release verdict or its records.
    The public resolver and the remaining evidence are fixed. -/
namespace SoraSwap.NativeRecalculation
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open NativeSeries (Settings Block)
open SignerTimeline (Population)
variable {n : Nat} {p : Population} {table : List AssetPath.Rule} {fs : List AssetBinding.Function}
    {d : Settings n} {ρ τ : Resolution n}

theorem privateReview {x : NativeDisclosure.Receipt n}
    {book : List (Approval n)} {word : AssetIntent.Ticket → List AssetPath.Site}
    {host : Bool} {network : CanonicalRequest.Bytes} {users : MultiSigner.Directory}
    {cfg : NativeDisclosure.Verification} {window : NativeContinuity.Window n}
    (same : ∀ a ∈ NativeIntentFocus.select x.notices book, ∀ j,
      j < (word a.ticket).length → AmountPrivacy.Agrees ρ τ a.ticket j) :
    NativeContinuity.audit table fs host cfg network users ρ word window book
      d.chain d.encoding d.protect d.layout x =
    NativeContinuity.audit table fs host cfg network users (AmountPrivacy.replace ρ τ) word window book
      d.chain d.encoding d.protect d.layout x := by
  unfold NativeContinuity.audit NativeReview.audit
  dsimp only
  rw [AmountPrivacy.book same]
  rfl

open NativeSeries (packets review)
open NativeProgram (Store)
open NativePortfolio (Plan)
open MultiSigner (ledger)

def replace (τ : Resolution n) (b : Block p n) : Block p n :=
  { b with scope := { b.scope with resolve := AmountPrivacy.replace b.scope.resolve τ } }

def Same (τ : Resolution n) (b : Block p n) :=
  ∀ a ∈ b.scope.approvals, ∀ j, j < (b.scope.word a.ticket).length →
    AmountPrivacy.Agrees b.scope.resolve τ a.ticket j

variable {b : Block p n} {bs : List (Block p n)} {s : Ledger.State n} {w : Store}
  {plans : List (Plan n)}

theorem privatePacket (codec : ∀ k, p.fields k = BodyCodec.decode) (same : Same τ b) :
    review table fs d (b.packet table d s w) =
    review table fs d ((replace τ b).packet table d s w) := by
  apply Option.ext
  intro o
  rw [NativeSeries.Block.packet,NativeSeries.Block.packet,
    NativeSeries.review_iff (cfg := NativeDisclosure.verifier p) codec,
    NativeSeries.review_iff (cfg := NativeDisclosure.verifier p) codec]
  unfold NativeSeries.approved NativeShared.constrained NativeShared.audit
  have selected : ∀ a ∈ NativeIntentFocus.select (b.receipt d s w).notices b.scope.approvals,
      ∀ j, j < (b.scope.word a.ticket).length → AmountPrivacy.Agrees b.scope.resolve τ a.ticket j :=
    fun a mem => same a (List.mem_filter.mp mem).1
  rw [privateReview (d := d) selected]
  rfl

theorem privateAudit (codec : ∀ k, p.fields k = BodyCodec.decode) (same : ∀ b ∈ bs, Same τ b)
    (plan : Plan n) :
    NativeSeries.audit table fs (NativePortfolio.select d plan) plan.maximum (packets table d s w bs) =
    NativeSeries.audit table fs (NativePortfolio.select d plan) plan.maximum
      (packets table d s w (bs.map (replace τ))) := by
  have eq : NativeSeries.collect (packets table d s w bs) =
      NativeSeries.collect (packets table d s w (bs.map (replace τ))) ∧
      (packets table d s w bs).flatMap NativeSeries.Packet.requests =
        (packets table d s w (bs.map (replace τ))).flatMap NativeSeries.Packet.requests ∧
      (packets table d s w bs).mapM (review table fs (NativePortfolio.select d plan)) =
        (packets table d s w (bs.map (replace τ))).mapM (review table fs (NativePortfolio.select d plan)) := by
    have fresh : (packets table d s w bs).map NativeSeries.Packet.summary =
        (packets table d s w (bs.map (replace τ))).map NativeSeries.Packet.summary := by
      induction bs generalizing s w with
      | nil => rfl
      | cons b bs ih =>
        simp only [List.map_cons,packets]
        rw [ih (s := ledger s b.steps) (w := b.closing) (fun b' mem => same b' (List.mem_cons_of_mem _ mem))]
        rfl
    refine ⟨congrArg SharedStream.combine fresh,?_⟩
    clear fresh
    induction bs generalizing s w with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
      obtain ⟨one,two⟩ := ih (s := ledger s b.steps) (w := b.closing)
        (fun b' mem => same b' (List.mem_cons_of_mem _ mem))
      simp only [List.map_cons,packets,List.flatMap_cons,List.mapM_cons]
      have hit : review table fs (NativePortfolio.select d plan) (b.packet table d s w) =
          review table fs (NativePortfolio.select d plan) ((replace τ b).packet table d s w) :=
        privatePacket (d := NativePortfolio.select d plan) codec (same b List.mem_cons_self)
      rw [one,hit,two]
      exact ⟨rfl,rfl⟩
  unfold NativeSeries.audit NativeSeries.capacity
  rw [eq.1,eq.2.1,eq.2.2]

theorem privateRun (codec : ∀ k, p.fields k = BodyCodec.decode) (same : ∀ b ∈ bs, Same τ b) :
    NativePortfolioProof.run table fs d plans (packets table d s w bs) =
      NativePortfolioProof.run table fs d plans (packets table d s w (bs.map (replace τ))) := by
  apply Option.ext
  intro os
  simp only [NativePortfolioProof.run_iff,NativePortfolio.one,NativeLabelIssuer.run_eq,
    Option.map_eq_some_iff,Prod.mk.injEq,true_and,exists_eq_right,privateAudit codec same]

theorem privateRelease (codec : ∀ k, p.fields k = BodyCodec.decode) (same : ∀ b ∈ bs, Same τ b)
    (xs : List (PrivateHistory.Observation p)) (a : NativePrivateRelease.Inspection) :
    release table fs d plans s w bs xs a =
    release table fs d plans s w (bs.map (replace τ)) xs a := by
  have gates : scope s bs = scope s (bs.map (replace τ)) ∧
      priced d bs = priced d (bs.map (replace τ)) := by
    clear same
    induction bs generalizing s with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
      obtain ⟨one,two⟩ := ih (s := ledger s b.steps)
      unfold priced at two ⊢
      simp only [List.map_cons,scope,List.all_cons,one,two]
      exact ⟨rfl,rfl⟩
  unfold release NativeRequest.release NativeEdRelease.release NativePrivateRelease.release
    NativePrivateHistory.output NativeCredentials.run
  rw [gates.1,gates.2,privateRun codec same]

end SoraSwap.NativeRecalculation
