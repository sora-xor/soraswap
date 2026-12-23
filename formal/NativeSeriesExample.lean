/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeries
import NativeSharedWalletExample

/-!
A funded synthetic reserve followed by a second interval with new controls,
no approvals and no additional allowance. The second interval can repeat a
browser release. An exposure on that alias invalidates the series even
though the new interval has no calls or posted debits.
-/
namespace SoraSwap.NativeSeriesExample

open NativeSeries (Settings Scope Block Packet Runs Ready pack packets review collect audit capacity)
open NativeDirectory.Reserve (window manager)
open NativeIntent.Reserve (approval request resolver)
open NativeReview.Reserve (word)
open NativeOwnerPayment (users encoding protect history)
open NativeOwnerDelivery (delivery)
open NativeDisclosure (verifier Receipt)
open NativeDisclosureExample (receipt)
open NativeScaleExamples (m)
open NativePolicyExample (opening pay rows)
open SignedFunding (start output root unit)
open NativeCompact (Record)
open PermitFunding (people)
open NativeProgram (Store)
open NativeFinite (Defaults)
open CoverExecution (Controls)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetIntent (Ticket)
open MultiSigner (ledger invocations)
open NativeSharedExample (budget)
open SharedStream (check)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {e : Entry} {out : Record} {z : Store}
  {k : Controls 2} {v : Ticket → SwapIntent.Venue 2} {h : Ticket → N3xIntent.Snapshot 2}
  {v' : Ticket → SwapIntent.Venue 2} {h' : Ticket → N3xIntent.Snapshot 2} {pad : Defaults}

def settings (v : Ticket → SwapIntent.Venue 2) (h : Ticket → N3xIntent.Snapshot 2) (pad : Defaults) :
    Settings 2 :=
  ⟨369,encoding,protect,m,⟨people.verification 0,7,0,fun _ => unit⟩,v,h,pad⟩

def fund (e : Entry) (k : Controls 2) (v : Ticket → SwapIntent.Venue 2)
    (h : Ticket → N3xIntent.Snapshot 2) (z : Store) : Block people 2 :=
  ⟨⟨request.network,users,resolver,word,window k v h,[approval],[request,request]⟩,
    history e delivery,[pay],rows,z⟩

def later (k : Controls 2) (v : Ticket → SwapIntent.Venue 2)
    (h : Ticket → N3xIntent.Snapshot 2) (z : Store) (leak : Bool) : Block people 2 :=
  ⟨⟨request.network,users,resolver,word,
    .cover (manager k) (CoverExecution.Projection.initial output) v h,[],[]⟩,
    [.observe (if leak then .exposeKey 1 else .send 1 (.browser delivery))],[],[],z⟩

def blank : Record := ⟨[],⟨[],[],[],[]⟩⟩

theorem reviewed
    (host : AssetPath.internal table start (invocations (history e delivery)) = true)
    (ok : NativeSharedWalletExample.check table fs e (window k v h) v' h' pad unit = some out) :
    review table fs (settings v' h' pad)
      ((fund e k v h z).packet table (settings v' h' pad) start opening) = some out := by
  rw [Block.packet,NativeSeries.review_eq (fun _ => rfl)]
  have localCheck : (fund e k v h z).internal table start = true := host
  have same : (fund e k v h z).receipt (settings v' h' pad) start opening = receipt e := rfl
  rw [localCheck,same]
  dsimp only [fund,settings,Settings.policy]
  exact ok

private theorem ready (exec : NativeRestart.Chain opening [pay] rows z) :
    Ready (settings v' h' pad) start opening (fund e k v h z) := by
  refine ⟨⟨CoverExecution.initialized _ SignedFunding.backed,rfl⟩,?_,exec⟩
  change LedgerScale.Budget m.scale start (ScaleHistory.planned (invocations (history e delivery)))
  have invs : invocations (history e delivery) = invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  rw [invs]
  exact NativeFunding.budget e

theorem runs (exec : NativeRestart.Chain opening [pay] rows z)
    (k' : Controls 2) (leak : Bool) :
    Runs (settings v' h' pad) start opening [fund e k v h z,later k' v' h' z leak] z := by
  have safe : LedgerScale.Safe m.scale output :=
    (LedgerScale.commit_safe NativeFunding.safe (NativeFunding.budget e) SignedFunding.allow).1
  refine .cons (ready exec) (.cons ?_ (.nil ..))
  refine ⟨⟨CoverExecution.initialized _ safe.backed,rfl⟩,?_,.empty _⟩
  cases leak <;> exact ⟨by simp [later,invocations,ScaleHistory.planned],safe.capacity⟩

theorem second (k' : Controls 2) (leak : Bool) :
    review table fs (settings v' h' pad)
      ((later k' v' h' z leak).packet table (settings v' h' pad) output z) = some blank := by
  rw [Block.packet,NativeSeries.review_iff (fun _ => rfl)]
  constructor
  · have binding : (NativeSharedWallet.account m (budget unit)).account =
        NativeOwnerRules.owner encoding (budget unit).key := NativeOwnerPayment.payer_id
    have empty : (NativeFinite.reduce (verifier people) users []
        ((later k' v' h' z leak).receipt (settings v' h' pad) output z)).settings.verification =
        [] := by cases leak <;> rfl
    change NativeSharedWallet.screen encoding protect m (budget unit)
      (NativeFinite.reduce (verifier people) users [] _) = true
    rw [NativeSharedWallet.screen,empty,binding]
    simp [NativeSharedWallet.unique,protect]
  · have blankReceipts : (later k' v' h' z leak).receipt (settings v' h' pad) output z =
        ⟨[if leak then .exposure 1 else .release 1 request true],[],⟨[],[],[],[]⟩,true⟩ := by
      cases leak <;> rfl
    have internal : (later k' v' h' z leak).internal table output = true := by cases leak <;> rfl
    rw [blankReceipts,internal]
    dsimp only [later,settings]
    cases leak <;> rfl

/-- Neither the size of the cap nor changes in another scope's approval
    book can permit a second posting of the same request. -/
def Fresh (table : List Rule) (fs : List AssetBinding.Function) (d : Settings 2)
    (first : Packet 2) : Prop :=
  ∀ (x : Receipt 2) (scope : Scope 2) (host : Bool) (ys : List (Packet 2)),
    pack (verifier people) d scope host x ∈ ys →
    ∀ b ∈ NativeContinuity.payments x.notices, ∀ i, b.tag = some (i,request) →
    check (collect (first :: ys)) = false ∧
      ∀ maximum, audit table fs d maximum (first :: ys) = none

private theorem clash {x : Packet 2} {y : Packet 2} {ys : List (Packet 2)}
    {tag : Option (SigningBoundary.Seed × CanonicalRequest.Request)}
    (first : x.summary.payments.map SharedStream.request = [tag])
    (mem : y ∈ ys) (again : tag ∈ y.summary.payments.map SharedStream.request) :
    check (collect (x :: ys)) = false := by
  apply Bool.eq_false_iff.mpr
  rw [check,SharedStream.Summary.computed,SharedStream.inspect]
  intro ok
  have unique := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  rw [collect,SharedStream.payments,List.map_cons,List.flatMap_cons,List.map_append,first,
    List.singleton_append,List.nodup_cons] at unique
  obtain ⟨pay,hit,equal⟩ := List.mem_map.mp again
  exact unique.1 (List.mem_map.mpr ⟨pay,List.mem_flatMap.mpr
    ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,hit⟩,equal⟩)

theorem fresh : Fresh table fs (settings v' h' pad)
    ((fund e k v h z).packet table (settings v' h' pad) start opening) := by
  intro x scope host ys mem b hit i tag
  let first := (fund e k v h z).packet table (settings v' h' pad) start opening
  have seen : first.summary.payments.map SharedStream.request =
      [some (people.verification 0,request)] := rfl
  have bad : check (collect (first :: ys)) = false := by
    refine clash seen mem ?_
    change some (people.verification 0,request) ∈
      (((NativeContinuity.payments x.notices).map
         (SharedStream.payment people.verification people.sha)).map SharedStream.request)
    rw [List.map_map]
    apply List.mem_map.mpr
    refine ⟨b,hit,?_⟩
    simp only [Function.comp_apply,SharedStream.request,SharedStream.payment,tag]
    rfl
  refine ⟨bad,?_⟩
  intro maximum
  rw [audit,bad]
  rfl

private theorem paired (x y : Packet 2) :
    check (collect [x,y]) =
      (check x.summary && check y.summary && SharedStream.compatible x.summary y.summary) := by
  simp only [collect,List.map_cons,List.map_nil,SharedStream.combine_right,
    List.foldr_cons,List.foldr_nil,SharedStream.merge_empty,SharedStream.check_merge]

private theorem cross (x y : SharedStream.Summary) (q : CanonicalRequest.Request)
    (msg : CanonicalRequest.Bytes) (key : SigningBoundary.Seed) (leak : Bool)
    (tags : x.payments = [some ⟨key,q,msg⟩]) (nonePaid : y.payments = [])
    (view : y.observations =
      [if leak then .exposure key else .release key msg (some q)]) :
    SharedStream.compatible x y = !leak := by
  simp only [SharedStream.compatible,tags,nonePaid,view]
  cases leak <;> simp [SharedStream.guard,SharedStream.safe] <;> exact ⟨rfl,rfl⟩

theorem preflight (k' : Controls 2) (leak : Bool) :
    let d := settings v' h' pad
    check (collect (packets table d start opening [fund e k v h z,later k' v' h' z leak])) =
      !leak := by
  let d := settings v' h' pad
  let first := (fund e k v h z).packet table d start opening
  let next := (later k' v' h' z leak).packet table d output z
  have left : check first.summary = true :=
    (SharedStream.summary_check (verifier people).verification (verifier people).sha
      ((receipt e).notices.map NativeInput.Notice.timing)
      (NativeContinuity.payments (receipt e).notices)).trans (NativeSharedExample.guard e).1
  have right : check next.summary = true := by cases leak <;> rfl
  have tags : first.summary.payments =
      [some ⟨people.verification 0,request,CanonicalRequest.signed (people.sha 0) request⟩] := rfl
  have noPay : next.summary.payments = [] := by cases leak <;> rfl
  have view : next.summary.observations =
      [if leak then .exposure (people.verification 0) else .release (people.verification 0)
        (CanonicalRequest.signed (people.sha 0) request) (some request)] := by cases leak <;> rfl
  have shape : packets table d start opening [fund e k v h z,later k' v' h' z leak] =
      [first,next] := by
    rw [packets,packets,packets,show ledger start (fund e k v h z).steps = output from rfl]
    rfl
  have ok : check (collect [first,next]) = !leak :=
    (paired first next).trans (by
      rw [left,right,Bool.true_and,Bool.true_and]
      exact cross _ _ _ _ _ leak tags noPay view)
  exact (congrArg (fun ps => check (collect ps)) shape).trans ok

theorem total (k' : Controls 2) (leak : Bool) :
    let d := settings v' h' pad
    capacity d (packets table d start opening [fund e k v h z,later k' v' h' z leak]) = unit := by
  dsimp only
  rw [NativeSeries.allowances]
  exact NativeSharedExample.single unit

theorem decision
    (host : AssetPath.internal table start (invocations (history e delivery)) = true)
    (ok : NativeSharedWalletExample.check table fs e (window k v h) v' h' pad unit = some out)
    (k' : Controls 2) (leak : Bool) (maximum : Nat) :
    let d := settings v' h' pad
    audit table fs d maximum
        (packets table d start opening [fund e k v h z,later k' v' h' z leak]) =
      if !leak && decide (unit ≤ maximum) then some [out,blank] else none := by
  dsimp only
  rw [audit,preflight,total]
  split
  · rw [packets,packets,packets,List.mapM_cons,reviewed host ok]
    have close : ledger start (fund e k v h z).steps = output := rfl
    rw [close,show (fund e k v h z).closing = z from rfl,List.mapM_cons,second]
    rfl
  · rfl

theorem alone
    (host : AssetPath.internal table start (invocations (history e delivery)) = true)
    (ok : NativeSharedWalletExample.check table fs e (window k v h) v' h' pad unit = some out)
    (maximum : Nat) :
    let d := settings v' h' pad
    audit table fs d maximum (packets table d start opening [fund e k v h z]) =
      if unit ≤ maximum then some [out] else none := by
  let d := settings v' h' pad
  let x := (fund e k v h z).packet table d start opening
  have bound : capacity d [x] = unit := NativeSharedExample.single unit
  have yes : check x.summary = true :=
    (SharedStream.summary_check (verifier people).verification (verifier people).sha
      ((receipt e).notices.map NativeInput.Notice.timing)
      (NativeContinuity.payments (receipt e).notices)).trans (NativeSharedExample.guard e).1
  change audit table fs d maximum [x] = _
  rw [audit,bound]
  simp only [collect,List.map_cons,List.map_nil,SharedStream.combine_right,
    List.foldr_cons,List.foldr_nil,SharedStream.merge_empty,yes,Bool.true_and,decide_eq_true_eq]
  split
  · rw [List.mapM_cons,show review table fs d x = some out from reviewed host ok]
    rfl
  · rfl

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  NativeScale.Matches m start opening.numeric.ledger ∧ LedgerScale.Safe m.scale start ∧
  ∃ e ∈ entries, e.name = root ∧ ∃ out, NativeCompact.inspect table out = true ∧
    ∀ k v h, ∃ z, ∀ v' h' pad,
      let d := settings v' h' pad
      let first := fund e k v h z
      let issue := packets table d start opening (p := people)
      Runs d start opening [first] z ∧
      audit table fs d unit (issue [first]) = some [out] ∧
      audit table fs d (unit - 1) (issue [first]) = none ∧
      Fresh table fs d (first.packet table d start opening) ∧
      ∀ k',
        let next := later k' v' h' z
        let ps := fun leak => issue [first,next leak]
        (∀ leak, Runs d start opening [first,next leak] z ∧
          review table fs d ((next leak).packet table d output z) = some blank ∧
          capacity d (ps leak) = unit) ∧
        audit table fs d unit (ps false) = some [out,blank] ∧
        audit table fs d (unit - 1) (ps false) = none ∧
        check (collect (ps true)) = false ∧
        ∀ maximum, audit table fs d maximum (ps true) = none

theorem verified (prior : NativeSharedWalletExample.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,inspect,each⟩ := prior
  refine ⟨NativeFunding.matches_initial,NativeFunding.safe,e,mem,name,out,inspect,?_⟩
  intro k v h
  obtain ⟨⟨host,_,z,exec,_⟩,test⟩ := each k v h
  refine ⟨z,?_⟩
  intro v' h' pad
  have ok := (test v' h' pad).1
  dsimp only
  refine ⟨.cons (ready exec) (.nil ..),?_,?_,fresh,?_⟩
  · rw [alone host ok,ite_eq_left (Nat.le_refl _)]
  · rw [alone host ok,ite_eq_right (by decide +kernel)]
  intro k'
  refine ⟨fun leak => ⟨runs exec k' leak,second k' leak,total k' leak⟩,?_,?_,preflight k' true,?_⟩
  · rw [decision host ok]
    rfl
  · rw [decision host ok]
    rfl
  · intro maximum
    rw [decision host ok]
    rfl

end SoraSwap.NativeSeriesExample
