/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteOrigin
import SoraSwap.CodeRouteInterval
import SoraSwap.CodeRoutePublication
import SoraSwap.ImageEarliest

/-!
Attribute a returned row to a unique invocation and signed request in
one audited history. The position of the invocation matters even when
the swap quantities coincide. The uniqueness statement uses the whole
history, including the signing evidence. A public row alone does not
supply that evidence.
-/
namespace SoraSwap.CodeRouteAttribution
open CodeRouteInterval (Inside Fresh)
open CodeRouteMirror (Snapshot readRow words)
open CodeRouteRecord (head)
open CodeRoutePosted (routed)
open CodeRouteBundle (Checked)
open CodePolicy (Loaded)
open MultiSigner (Step Call ledger events)
open PostedHistory (Policy Batch batch posted)
open SignerTimeline (Population)
open SwapHistory (State Sound)

structure History (p : Population) (n : Nat) where
  policy : Policy n
  pool : SwapPosted.Pool n
  height : Batch n → Nat
  base : Snapshot
  start : State n
  steps : List (Step p n)
  allow : EffectAudit.Permits n

structure Source (p : Population) (n : Nat) where
  before : List (Step p n)
  call : Call n
  after : List (Step p n)
  settled : Ledger.State n
  route : SwapIntent.Route
  approval : AssetPermit.Approval n
  amounts : SwapIntent.Quote n
  request : CanonicalRequest.Accepted
  profile : Nat
  delivery : BrowserSubmission.Delivery (p.context profile)

variable {p : Population} {n : Nat} {x : Loaded} {hash : CodeTargets.Hash}
  {dir : CodeTargets.Directory} {h : History p n} {id : Int} {s other : Source p n}

structure Audited (h : History p n) : Prop where
  initial : Sound h.pool.market h.start
  scan : ∃ z, PostedHistory.scan (SwapPosted.step h.policy h.pool) h.start
    (posted h.start.ledger h.steps) = some z
  directory : SharedSafety.Coherent (events h.steps)
  audit : SharedSafety.accept h.policy.users h.start.ledger h.steps h.allow = true
  codec : ∀ key, p.fields key = BodyCodec.decode
  router : ∀ key, (h.policy.users key).resolve h.pool.routerAddress = some CodeSwap.owner

def count (h : History p n) := (posted h.start.ledger h.steps).countP routed

def read (x : Loaded) (h : History p n) (id : Int) :=
  (CodeRoutePosted.result x h.policy h.pool h.height h.base h.start h.steps).bind
    (fun final => readRow x.file final id)

def data (h : History p n) (s : Source p n) :=
  words (CodeRouteApproval.record (h.pool.snapshot s.approval.ticket) s.amounts
    (h.height (batch s.call)))

structure Origin (x : Loaded) (h : History p n) (id : Int) (s : Source p n) : Prop where
  split : h.steps = s.before ++ .invoke s.call :: s.after
  ran : Ledger.run s.call.inv.auth (ledger h.start.ledger s.before) s.call.inv.ops = some s.settled
  active : s.call.inv.ops ≠ []
  name : s.call.inv.entry.name = s.route.name
  via : s.route.via = true
  index : id = ↑(h.base.state head + (posted h.start.ledger s.before).countP routed + 1)
  release : ∃ u v, CodeRouteRelease.Released x h.policy h.pool h.height h.base h.start u v
    s.settled h.steps s.before s.after s.call h.allow s.route s.approval s.amounts
    s.request s.profile s.delivery

theorem Origin.valid (proof : Origin x h id s) :
    Inside h.base (count h) id ∧ read x h id = some (.returned (data h s)) := by
  obtain ⟨_,_,signed⟩ := proof.release
  have lt := CodeRouteOrigin.index_lt proof.split proof.ran proof.active proof.name proof.via
  rw [proof.index]
  exact ⟨by unfold Inside count; omega,signed.readback⟩

theorem Origin.unique (proof : Origin x h id s) (alt : Origin x h id other) :
    s = other := by
  rcases s with ⟨l,y,r,t,route,a,q,req,j,d⟩
  rcases other with ⟨l',y',r',t',route',a',q',req',j',d'⟩
  rcases proof with ⟨cut,ran,active,name,via,idx,u,v,first⟩
  rcases alt with ⟨cut',ran',active',name',via',idx',u',v',second⟩
  have same : (posted h.start.ledger l').countP routed =
      (posted h.start.ledger l).countP routed := by
    dsimp only at idx idx'
    omega
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ :=
    CodeRouteOrigin.unique cut ran active name via rfl cut' ran' active' name' via' same
  have tag : (a.ticket.key,req) = (a'.ticket.key,req') :=
    Option.some.inj (first.paid.tag.symm.trans second.paid.tag)
  obtain ⟨key,rfl⟩ := Prod.mk.inj tag
  have eq : a' = a := first.signed.unique a' second.paid.applied.issued.record.1
    key.symm second.paid.request
  subst a'
  have amount : q = q' := Option.some.inj
    (first.paid.applied.quote.symm.trans second.paid.applied.quote)
  subst q'
  obtain ⟨rfl,delivery⟩ := ImageEarliest.unique first.earliest second.earliest
  cases eq_of_heq delivery
  rfl

theorem origin (image : Checked x hash dir) (ok : Audited h)
    (inside : Inside h.base (count h) id) : ∃ s, Origin x h id s := by
  obtain ⟨z,scan⟩ := ok.scan
  obtain ⟨k,lt,idx⟩ := CodeRouteInterval.insideIndex inside
  obtain ⟨l,y,r,t,route,cut,ran,active,name,via,index⟩ := CodeRouteOrigin.exists_at lt
  obtain ⟨u,v,a,q,req,j,d,release⟩ := CodeRouteRelease.released image h.height h.base
    ok.initial scan ok.directory ok.audit ok.codec ok.router cut ran active name via
  exact ⟨⟨l,y,r,t,route,a,q,req,j,d⟩,cut,ran,active,name,via,by rw [← index] at idx; exact idx,
    u,v,release⟩

/-- No precondition on earlier records. A change in the answer, including
    a change from missing to present, must have a unique signed source. -/
theorem changed (image : Checked x hash dir) (ok : Audited h)
    (different : read x h id ≠ readRow x.file h.base id) :
    ∃ s, Origin x h id s ∧ read x h id = some (.returned (data h s)) ∧
      ∀ other, Origin x h id other → other = s := by
  obtain ⟨_,scan⟩ := ok.scan
  have inside : Inside h.base (count h) id := by
    apply Classical.byContradiction
    intro outside
    apply different
    apply CodeRouteInterval.frame image
    rw [CodeRoutePosted.length h.height ok.initial scan]
    exact outside
  obtain ⟨s,source⟩ := origin image ok inside
  exact ⟨s,source,source.valid.2,fun _ alt => alt.unique source⟩

/-- Under the opening freshness invariant all successful replies above
    the old head have this property, including a trader with ID zero. -/
theorem attributed (image : Checked x hash dir) (ok : Audited h) (fresh : Fresh h.base)
    (above : (h.base.state head : Int) < id) (reply : List Nat) :
    read x h id = some (.returned reply) ↔
      ∃ s, Origin x h id s ∧ reply = data h s ∧
        ∀ other, Origin x h id other → other = s := by
  constructor
  · intro hit
    have absent := (image.mirrors.bound.missing h.base id).mpr (fresh id above)
    have different : read x h id ≠ readRow x.file h.base id := by
      rw [hit,absent]
      intro e
      cases e
    obtain ⟨s,proof,exactRow,unique⟩ := changed image ok different
    exact ⟨s,proof,CodeRouteMirror.Result.returned.inj (Option.some.inj
      (hit.symm.trans exactRow)),unique⟩
  · rintro ⟨s,proof,rfl,_⟩
    exact proof.valid.2

theorem freshAfter (image : Checked x hash dir) (h : History p n) (fresh : Fresh h.base) :
    ∃ final, CodeRoutePosted.result x h.policy h.pool h.height h.base h.start h.steps =
      some final ∧ Fresh final := by
  rw [CodeRoutePosted.result,CodeRouteMirror.fromLog image.history]
  exact ⟨_,rfl,fresh.after _⟩

theorem Origin.payment (proof : Origin x h id s) :
    let v := h.pool.snapshot s.approval.ticket
    let before := ledger h.start.ledger s.before
    let q := s.amounts
    read x h id = some (.returned [q.trader.val,CodeRoutePrograms.code v.base,q.amount,
      q.paid,q.minimum,h.height (batch s.call)]) ∧
    CodeRouteBinding.read s.route s.approval.ticket =
      some (q.amount,(CodeRoutePrograms.code v.base : Int),q.minimum) ∧
    s.settled.balance v.input q.trader + q.amount = before.balance v.input q.trader ∧
    s.settled.balance v.output q.trader = before.balance v.output q.trader + q.paid ∧
    0 < q.paid ∧ q.minimum ≤ q.paid ∧
    (∀ c, s.settled.balance c v.router = before.balance c v.router) ∧
    SwapIntent.Settlement v s.route q before s.settled ∧
    SharedSafety.Protected h.steps s.approval.ticket.key := by
  obtain ⟨_,_,release⟩ := proof.release
  have settled := release.signed.completed _ _ _ proof.ran
  exact ⟨proof.valid.2,(CodeRouteBinding.words proof.via release.paid.applied.quote).1,
    settled.full (CodeRouteBinding.routed proof.via).2.1,settled.traderReceived,
    release.signed.output.1,release.signed.output.2,settled.unchanged proof.via,settled,
    release.secure.privateKey⟩

theorem Origin.later {j : Int} (proof : Origin x h id s) (next : Origin x h j other)
    (order : id < j) : batch other.call ∈ posted s.settled s.after := by
  have left := PostedHistory.occurrence proof.split proof.ran proof.active
  have right := PostedHistory.occurrence next.split next.ran next.active
  have lt : (posted h.start.ledger s.before).countP routed <
      (posted h.start.ledger other.before).countP routed := by
    rw [proof.index,next.index] at order
    omega
  rcases List.append_eq_append_iff.mp (left.symm.trans right) with
    ⟨extra,more,rest⟩ | ⟨extra,more,_⟩
  · cases extra with
    | nil => simp [more] at lt
    | cons first tail =>
      rw [(List.cons.inj rest).2]
      exact List.mem_append_right _ List.mem_cons_self
  · rw [more,List.countP_append] at lt
    omega

/-- Even if two rows have identical contents, the same verification key
    cannot fund both with the same request or the same signing message. -/
theorem Origin.noReuse {j : Int} (proof : Origin x h id s) (next : Origin x h j other)
    (order : id < j) (same : p.verification other.approval.ticket.key =
      p.verification s.approval.ticket.key) :
    other.request.val ≠ s.request.val ∧
    CanonicalRequest.signed (p.sha other.approval.ticket.key) other.request.val ≠
      CanonicalRequest.signed (p.sha s.approval.ticket.key) s.request.val := by
  obtain ⟨_,_,earlier⟩ := proof.release
  obtain ⟨_,_,later⟩ := next.release
  exact earlier.secure.unused _ (proof.later next order) _ _
    (by simp [batch,later.paid.tag]) same

theorem Origin.publication (proof : Origin x h id s) (image : Checked x hash dir)
    {names : CodePublicFrame.Names n} {scope : String} {codecs : ResponseTokens.Codecs}
    {creds : ClientEcho.Credentials} {idle : List Nat} {texts : List String}
    (scan : CodeRoutePublication.passes names scope h.base h.policy h.pool h.height h.start
      h.steps codecs creds idle texts = true) :
    ∃ files, CodeRoutePublication.output x names scope h.base h.policy h.pool h.height h.start
      h.steps = some files ∧
      let raw := (files.map Prod.snd).flatten
      CodeRoutePublication.Safe p s.approval.ticket.key codecs texts raw ∧
      CodeRoutePublication.Safe p s.profile codecs texts raw := by
  obtain ⟨_,_,release⟩ := proof.release
  obtain ⟨files,eq,charged,all⟩ := CodeRoutePublication.protectedInterval image release scan
  exact ⟨files,eq,charged,all _ (.inl release.used)⟩

end SoraSwap.CodeRouteAttribution
