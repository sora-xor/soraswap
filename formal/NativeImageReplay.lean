/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSourceReplay
import NativeImageIndex
import SoraSwap.ImageProtection

/-!
Locate each principal operation from a signed invocation at its actual
position among the relevant native events. Retain both full trace cuts,
including auxiliary events, and the matched ledger states at each cut.
-/
namespace SoraSwap.NativeImageReplay
open Iroha (AccountId LedgerEvent)
open NativeDisclosure (capture verifier)
open NativeContinuity (Window)
open NativeDirect (Row)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativeOwnerRules (Encoding)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open NativeSlice (rows)
open NativeSourceTrace (Boundary)
open NativeSourceReview (policy evidence)
open NativeShared (constrained Limit)
open MultiSigner (Directory Step invocations ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)
open PostedHistory (Policy posted Batch)
open SourceBatch (Inputs)
open SharedSafety (Coherent)
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {m : Layout n} {out : Record}
  {s t : Ledger.State n} {xs l tail : List (Step p n)} {v : SourcePrivate.View n}
  {w z : Store} {call : MultiSigner.Call n}

theorem locate {es before after : List LedgerEvent} {event : LedgerEvent}
    (order : es.filter relevant = before ++ event :: after) :
    ∃ pre post, es = pre ++ event :: post ∧ pre.filter relevant = before ∧
      post.filter relevant = after := by
  induction es generalizing before with
  | nil => simp at order
  | cons e es ih =>
    rw [List.filter_cons] at order
    split at order
    · rename_i keep
      cases before with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at order
        exact ⟨[],es,by simp [order.1],rfl,order.2⟩
      | cons a rest =>
        obtain ⟨eq,h⟩ := List.cons.inj order
        obtain ⟨pre,post,cut,front,last⟩ := ih h
        exact ⟨e :: pre,post,by simp [cut],by simp [keep,front,← eq],last⟩
    · rename_i drop
      obtain ⟨pre,post,cut,front,last⟩ := ih order
      exact ⟨e :: pre,post,by simp [cut],by simp [drop,front],last⟩

theorem principal {before : List (Ledger.Op n)} {op : Ledger.Op n}
    {u v : Ledger.State n}
    (start : Ledger.run (fun _ _ => true) s before = some u)
    (endRow : Ledger.run (fun _ _ => true) s (before ++ [op]) = some v) :
    Ledger.step (fun _ _ => true) u op = some v := by
  induction before generalizing s with
  | nil =>
    cases start
    simpa [Ledger.run] using endRow
  | cons a rest ih =>
    rw [Ledger.run] at start
    rw [List.cons_append,Ledger.run] at endRow
    cases act : Ledger.step (fun _ _ => true) s a with
    | none => simp [act] at start
    | some y =>
      simp only [act,Option.bind_some] at start endRow
      exact ih start endRow

def Located (s t : Ledger.State n) (xs l : List (Step p n)) (call : MultiSigner.Call n)
    (tail : List (Step p n)) (m : Layout n) (w z : Store) (out : Record) :=
  ∀ before op after, call.inv.ops = before ++ op :: after →
    ∃ pre post u b u' b',
      trace (rows out.groups) = pre ++ m.event op :: post ∧
      pre.filter relevant = ((posted s l).flatMap Batch.ops ++ before).map m.event ∧
      post.filter relevant = (after ++ (posted t tail).flatMap Batch.ops).map m.event ∧
      Boundary m s (ledger s xs) w z (posted s xs) pre (m.event op :: post) u b ∧
      Boundary m s (ledger s xs) w z (posted s xs) (pre ++ [m.event op]) post u' b' ∧
      relevant (m.event op) = true ∧ Ledger.step (fun _ _ => true) u op = some u' ∧
      (m.event op).apply b = .ok b'

theorem positions (native : NativeSourceTrace.Result v s xs m w z out)
    (cut : xs = l ++ .invoke call :: tail)
    (paid : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t)
    (active : call.inv.ops ≠ []) : Located s t xs l call tail m w z out := by
  intro before op after pos
  have order : (trace (rows out.groups)).filter relevant =
      ((posted s l).flatMap Batch.ops ++ before).map m.event ++ m.event op ::
        (after ++ (posted t tail).flatMap Batch.ops).map m.event := by
    rw [native.ordered _ native.batches,PostedHistory.occurrence cut paid active]
    simp [PostedHistory.batch,pos]
  obtain ⟨pre,post,eq,front,back⟩ := locate order
  obtain ⟨u,b,prior⟩ := native.cuts _ native.batches _ _ eq
  have later : trace (rows out.groups) = (pre ++ [m.event op]) ++ post := by simp [eq]
  obtain ⟨u',b',next⟩ := native.cuts _ native.batches _ _ later
  have applied : (m.event op).apply b = .ok b' := by
    have ok := next.prior
    rw [Iroha.replay_append,prior.prior] at ok
    obtain ⟨y,app,stop⟩ := Iroha.replay_cons_ok (es := []) (e := m.event op) (l := b) ok
    cases stop
    exact app
  have live : relevant (m.event op) = true := by
    have hit : m.event op ∈ (trace (rows out.groups)).filter relevant := by
      rw [order]
      exact List.mem_append_right _ List.mem_cons_self
    exact (List.mem_filter.mp hit).2
  let leading := (posted s l).flatMap Batch.ops ++ before
  have rank : (pre.filter relevant).length = leading.length := by rw [front,List.length_map]
  have rank' : ((pre ++ [m.event op]).filter relevant).length = leading.length + 1 := by
    simp [live,rank]
  have all : (posted s xs).flatMap Batch.ops =
      leading ++ op :: (after ++ (posted t tail).flatMap Batch.ops) := by
    rw [PostedHistory.occurrence cut paid active]
    simp [PostedHistory.batch,pos,leading]
  have left := prior.before
  have right := next.before
  rw [rank,all,List.take_left] at left
  rw [rank',all,List.take_add_one,List.take_left,List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self] at right
  exact ⟨pre,post,u,b,u',b',eq,front,back,prior,next,live,principal left right,applied⟩

theorem posting {op : Ledger.Op n} {i : Nat}
    (seen : ((posted s xs).flatMap Batch.ops)[i]? = some op) :
    ∃ front x back finish first last,
      xs = front ++ .invoke x :: back ∧
      Ledger.run x.inv.auth (ledger s front) x.inv.ops = some finish ∧
      x.inv.ops = first ++ op :: last ∧
      ((posted s front).flatMap Batch.ops).length + first.length = i := by
  induction xs generalizing s i with
  | nil => contradiction
  | cons y ys ih =>
    rw [show y :: ys = [y] ++ ys from rfl,PostedHistory.append,List.flatMap_append] at seen
    by_cases earlier : i < ((posted s [y]).flatMap Batch.ops).length
    · rw [List.getElem?_append_left earlier] at seen
      rcases PrivateCount.single s y with empty|⟨x,t,rfl,ran,_,eq⟩
      · simp [empty] at earlier
      simp only [eq,List.flatMap_cons,List.flatMap_nil,List.append_nil,PostedHistory.batch] at earlier seen
      have atIndex := List.getElem?_eq_getElem earlier
      have split := (List.take_append_drop i x.inv.ops).symm
      rw [List.drop_eq_getElem_cons earlier,Option.some.inj (atIndex.symm.trans seen)] at split
      refine ⟨[],x,ys,t,_,_,rfl,ran,split,?_⟩
      change 0 + (x.inv.ops.take i).length = i
      rw [Nat.zero_add,List.length_take,Nat.min_eq_left (Nat.le_of_lt earlier)]
    rw [List.getElem?_append_right (Nat.le_of_not_gt earlier)] at seen
    obtain ⟨front,x,back,t,first,last,split,paid,legs,rank⟩ := ih seen
    refine ⟨[y] ++ front,x,back,t,first,last,by simp [split],?_,legs,?_⟩
    · rw [SharedSeries.ledger_append]; exact paid
    rw [PostedHistory.append,List.flatMap_append,List.length_append,Nat.add_assoc,rank]
    exact Nat.add_sub_of_le (Nat.le_of_not_gt earlier)

def Origins (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (env : Inputs n)
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (out : Record) :=
  ∀ pre event post, trace (rows out.groups) = pre ++ event :: post → relevant event = true →
    ∃ front call back finish k req first op last u v,
      xs = front ++ .invoke call :: back ∧
      Ledger.run call.inv.auth (ledger s front) call.inv.ops = some finish ∧
      call.tag = some (k,req) ∧
      ImageJournal.Receipt plan files reports ports x store env xs front call back finish k req ∧
      call.inv.ops = first ++ op :: last ∧ m.event op = event ∧
      (PostedLeg.log s front).length + first.length = (pre.filter relevant).length ∧
      OperationDelta.At call.inv.auth (ledger s front) first op last finish u v ∧
      PostedLeg.Frames s xs (pre.filter relevant).length call.inv.entry op u v

theorem origins {plan : Plan} {files : List Image} {reports : List Report}
    {ports : List Port} {x : Snapshot} {store : WriterArtifact.Snapshot} {env : Inputs n}
    (signed : ImageProtection.Result plan files reports ports x store env s xs)
    (native : NativeSourceTrace.Result v s xs m w z out) :
    Origins plan files reports ports x store env s xs m out := by
  intro pre event post cut live
  have actual : ((trace (rows out.groups)).filter relevant)[(pre.filter relevant).length]? =
      some event := by
    rw [cut,List.filter_append,List.filter_cons,ite_eq_left live,
      List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  rw [native.ordered _ native.batches,List.getElem?_map] at actual
  obtain ⟨op,hit,eq⟩ := Option.map_eq_some_iff.mp actual
  obtain ⟨l,call,tail,t,first,last,split,paid,legs,rank⟩ := posting hit
  have active : call.inv.ops ≠ [] := by simp [legs]
  obtain ⟨k,req,tag,receipt⟩ := signed.each l call tail t split paid active
  rw [SourceReplay.projection,List.length_map] at rank
  have ok := paid
  rw [legs] at ok
  obtain ⟨u,y,change⟩ := OperationDelta.run_iff.mp ok
  exact ⟨l,call,tail,t,k,req,first,op,last,u,y,split,paid,tag,receipt,legs,eq,rank,change,
    PostedLeg.frames split legs paid rank change⟩

theorem indexed {plan : Plan} {files : List Image} {reports : List Report}
    {ports : List Port} {x : Snapshot} {store : WriterArtifact.Snapshot} {env : Inputs n}
    (signed : ImageProtection.Result plan files reports ports x store env s xs)
    (native : NativeSourceTrace.Result v s xs m w z out) :
    NativeImageIndex.Bijection s xs m out := by
  refine ⟨?_,?_,fun _ _ _ => NativeImageIndex.Match.point,
    fun _ _ _ => NativeImageIndex.Match.leg,fun _ _ _ _ => NativeImageIndex.Match.before_iff⟩
  · intro i paid
    obtain ⟨cut,ran,leg⟩ := paid
    have active : i.call.inv.ops ≠ [] := by simp [leg]
    obtain ⟨pre,post,_,_,_,_,eq,prior,_,_,_,live,_⟩ :=
      positions native cut ran active _ _ _ leg
    refine ⟨⟨pre,m.event i.op,post⟩,⟨cut,ran,leg⟩,⟨eq,live⟩,rfl,?_⟩
    change (PostedLeg.log s i.front).length + i.first.length = (pre.filter relevant).length
    rw [prior,List.length_map,List.length_append,SourceReplay.projection,List.length_map]
    rfl
  intro a live
  obtain ⟨l,call,r,t,_,_,first,op,last,_,_,cut,ran,_,_,leg,eq,rank,_⟩ :=
    origins signed native _ _ _ live.1 live.2
  exact ⟨⟨l,call,r,t,first,op,last⟩,⟨cut,ran,leg⟩,live,eq,rank⟩

def At (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (limits : List (Limit n)),
    window.initial s → Coherent (MultiSigner.events xs) →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    let d := policy network users ρ book s xs
    ∀ ticks, (posted s xs).all (HookEvidence.check d ticks) = true →
      let env := evidence entries table fs d word window ticks
      ∀ store, ρ.storage.imported = x.imported →
        (ImageDisclosure.batch env.users s xs).all (ImageDisclosure.check plan files x store) = true →
        ImageProtection.Result plan files reports ports x store env s xs ∧
        ∀ f, NativeSourceReplay.Result d window (SourcePrivate.isolate env f) s xs m w z out limits ∧
          NativeImageIndex.Bijection s xs m out ∧
          NativeImageIndex.Joined plan files reports ports x store env s xs m w z out ∧
          Origins plan files reports ports x store env s xs m out ∧
          ∀ l call tail t, xs = l ++ .invoke call :: tail →
            Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t → call.inv.ops ≠ [] →
            ∃ k req, call.tag = some (k,req) ∧
              ImageJournal.Receipt plan files reports ports x store env xs l call tail t k req ∧
              Located s t xs l call tail m w z out

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {plan : Plan} {files : List Image} {reports : List Report} {ports : List Port}
    {x : Snapshot}, ImageProtection.At plan files reports ports entries table fs x →
    At plan files reports ports entries table fs x

theorem verified (source : NativeSourceReplay.Checked entries table fs) :
    Checked entries table fs := by
  intro plan files reports ports x app n p network users ρ word window book s xs chain enc
    protect m w cs rs z out limits initial directory codec start safe budget exec made d ticks hooks
    env store imports inspected
  have replay := source network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made ticks hooks
  unfold constrained at made
  split at made <;> try contradiction
  have accepted : SharedSafety.accept users s xs (WriterAudit.permits d) = true :=
    NativeSourceReview.unrestricted (NativeShared.accepted made)
  unfold NativeShared.audit NativeContinuity.audit NativeReview.audit at made
  dsimp only at made
  split at made <;> try contradiction
  split at made <;> try contradiction
  split at made <;> try contradiction
  rename_i reviews
  obtain ⟨aligned,hubs⟩ := Bool.and_eq_true_iff.mp reviews
  have swaps := (NativeSwapIntent.accepted.mp made).1
  have result := app store d word window.venue window.basket ticks s xs aligned swaps hubs hooks
    directory accepted codec imports inspected
  refine ⟨result,fun f => ⟨replay f,indexed result (replay f).physical,
    NativeImageIndex.joined result (replay f).physical,origins result (replay f).physical,?_⟩⟩
  intro l call tail t cut paid active
  obtain ⟨k,req,tag,receipt⟩ := result.each l call tail t cut paid active
  exact ⟨k,req,tag,receipt,positions (replay f).physical cut paid active⟩

end SoraSwap.NativeImageReplay
