/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSeriesProof
import SoraSwap.SwapPostconditions
import SoraSwap.SeedPostconditions
import SoraSwap.TickReconciliation
import SoraSwap.TickSettlement

/-!
Lift the product postconditions to each matching interval in an accepted
native series. Keep the actual approvals and intermediate product states.
An interval for a different product cannot supply these witnesses.
-/
namespace SoraSwap.NativeDelegatedPost
open NativeSeries (Settings Block Runs steps)
open NativeSeriesProof (approvals Interval Certified)
open NativeProgram (Store)
open NativeCompact (Record)
open NativeContinuity (Window Continuous)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open MultiSigner (Step ledger)
open PostedHistory (Policy batch Approved scan posted Batch)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)} {b : Block p n}
  {s : Ledger.State n} {w z : Store} {os : List Record} {maximum : Nat}
  {cfg : Policy n} {xs : List (Step p n)} {window : Window n}

def AtCall {α : Type} (step : α → Batch n → Option α) (start : α)
    (s : Ledger.State n) (l : List (Step p n)) (x : MultiSigner.Call n)
    (t : Ledger.State n) (r : List (Step p n)) (u v : α) :=
  scan step start (posted s l) = some u ∧ step u (batch x) = some v ∧
    ∃ finish, scan step v (posted t r) = some finish

def Swap (cfg : Policy n) (pool : SwapPosted.Pool n) (s t : Ledger.State n) (x : MultiSigner.Call n)
    (u v : SwapHistory.State n) :=
  ∃ a r q, u.ledger = s ∧ v.ledger = t ∧
    Approved cfg (batch x) a ∧ SwapPosted.Fixed pool r a.ticket ∧
    SwapContinuity.Applied (pool.policy cfg) u (SwapPosted.item (batch x) a) v a r q ∧
    SwapPostconditions.Post (pool.snapshot a.ticket) r q x s t

def Seed (cfg : Policy n) (c : SeedPosted.Manager n) (s t : Ledger.State n) (x : MultiSigner.Call n)
    (u v : SeedPosted.State n) :=
  ∃ a r actor i, u.ledger = s ∧ v.ledger = t ∧
    SeedPosted.Applied cfg c u x v a r actor i ∧ SeedPostconditions.Post c u v x actor i

/-- Locate a whole invocation in the compact record after filtering
    auxiliary effects. Both neighbours are fixed by the actual call cut. -/
def Located (m : NativeScale.Layout n) (o : Record) (s t : Ledger.State n)
    (l r : List (Step p n)) (ops : List (Ledger.Op n)) :=
  (NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant =
    NativeSeriesProof.expected m s l ++ ops.map m.event ++ NativeSeriesProof.expected m t r

theorem located {o : Record} {m : NativeScale.Layout n}
    (order : (NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant =
      NativeSeriesProof.expected m s xs)
    {l r : List (Step p n)} {x : MultiSigner.Call n} {t : Ledger.State n}
    (cut : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t) :
    Located m o s t l r x.inv.ops := by
  unfold Located
  rw [order,cut,NativeSeriesProof.expected_append,List.append_assoc]
  apply congrArg (List.append _)
  change NativeScale.events m (AssetHistory.journal (ledger s l)
      (x.inv :: MultiSigner.invocations r)) = _
  simp [AssetHistory.journal,ran,NativeScale.events,NativeSeriesProof.expected,List.map_map,
    Function.comp_def]

/-- Failure leaves no principal events at the call cut, even if
    some operations in the batch would have succeeded individually. -/
theorem omitted {o : Record} {m : NativeScale.Layout n}
    (order : (NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant =
      NativeSeriesProof.expected m s xs)
    {l r : List (Step p n)} {x : MultiSigner.Call n}
    (cut : xs = l ++ .invoke x :: r)
    (ran : Ledger.run x.inv.auth (ledger s l) x.inv.ops = none) :
    Located m o s (ledger s l) l r [] := by
  unfold Located
  rw [order,cut,NativeSeriesProof.expected_append,List.map_nil,List.append_nil]
  apply congrArg (List.append _)
  change NativeScale.events m (AssetHistory.journal (ledger s l)
      (x.inv :: MultiSigner.invocations r)) = _
  rw [AssetHistory.journal,ran]
  rfl

/-- Any segment of a posted word appears at its prefix offset, even
    when an identical transfer occurs earlier or later in the record. -/
theorem segment {o : Record} {m : NativeScale.Layout n}
    {l r : List (Step p n)} {t : Ledger.State n} {ops a b c : List (Ledger.Op n)}
    (ok : Located m o s t l r ops) (cut : ops = a ++ b ++ c) :
    (((NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant).drop
      ((NativeSeriesProof.expected m s l).length + a.length)).take b.length = b.map m.event := by
  rw [ok,cut,List.map_append,List.map_append]
  simp only [List.append_assoc,← List.drop_drop,List.drop_left]
  rw [← List.length_map (f := m.event) (as := a),List.drop_left,
    ← List.length_map (f := m.event) (as := b),List.take_left]

/-- Each fill has exactly four events at its own position in the
    principal trace, regardless of the other prices or directions. -/
theorem slice {m : NativeScale.Layout n} {o : Record} {t : Ledger.State n}
    {l r : List (Step p n)} {c : TwammIndexed.Manager n} {u v : TwammIndexed.State c}
    {now : Nat} {ops : List (Ledger.Op n)} {plan : TwammOnline.Plan n}
    {a b : List TwammReplay.Entry} {e : TwammReplay.Entry}
    (checked : TickReconciliation.Reconciled u v now ops plan)
    (wherePaid : Located m o s t l r
      ((TickReconciliation.fills u v now).flatMap (TwammOnline.effects c.host)))
    (cut : TickReconciliation.fills u v now = a ++ e :: b) :
    (TwammOnline.effects c.host e).length = 4 ∧
    (((NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant).drop
      ((NativeSeriesProof.expected m s l).length + 4 * a.length)).take 4 =
        (TwammOnline.effects c.host e).map m.event := by
  have routed : ∀ i ∈ a ++ e :: b, TwammOnline.routed i = true := by
    rw [← cut,checked.routes]
    exact fun _ hit => (List.mem_filter.mp hit).2
  have head := routed e (List.mem_append.mpr (.inr List.mem_cons_self))
  have pre := List.filter_eq_self.mpr
    (fun i hit => routed i (List.mem_append.mpr (.inl hit)) : ∀ i ∈ a, TwammOnline.routed i = true)
  have four := TwammPostconditions.length c.host [e]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_cons,head,
    ↓reduceIte,List.filter_nil,List.length_cons,List.length_nil] at four
  have len : (TwammOnline.effects c.host e).length = 4 := four
  have pos := segment (a := a.flatMap (TwammOnline.effects c.host))
    (b := TwammOnline.effects c.host e) (c := b.flatMap (TwammOnline.effects c.host))
    wherePaid (by rw [cut,List.flatMap_append,List.flatMap_cons,List.append_assoc])
  rw [TwammPostconditions.length,pre,len] at pos
  exact ⟨len,pos⟩

def Tick (m : NativeScale.Layout n) (o : Record) (opening : Ledger.State n)
    (l r : List (Step p n)) (cfg : Policy n) (c : TwammIndexed.Manager n)
    (s t : Ledger.State n) (x : MultiSigner.Call n)
    (u v : TwammIndexed.State c) :=
  ∃ a actor plan, u.ledger = s ∧ v.ledger = t ∧
    TwammPosted.Applied cfg c u x v a .tick actor .tick ∧
    TwammPostconditions.Ordered u v (c.now a.ticket) x.inv.ops plan ∧ 0 < v.processed ∧
    TickReconciliation.Reconciled u v (c.now a.ticket) x.inv.ops plan ∧
    TickSettlement.Receipt x.inv.auth s t x.inv.ops (TickSettlement.layout c.host)
      (TickReconciliation.fills u v (c.now a.ticket)) ∧
    FundingAdmission.permits c.market.auth s x.inv.ops = true ∧
    Located m o opening t l r
      ((TickReconciliation.fills u v (c.now a.ticket)).flatMap (TwammOnline.effects c.host))

structure Products (m : NativeScale.Layout n) (o : Record) (cfg : Policy n)
    (window : Window n) (s : Ledger.State n) (xs : List (Step p n)) : Prop where
  payments : ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → Located m o s t l r x.inv.ops
  rejected : ∀ l x r, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = none → Located m o s (ledger s l) l r []
  swaps : ∀ pool start hub, window = .swaps pool start hub →
    ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v, AtCall (SwapPosted.step cfg pool) start s l x t r u v ∧ Swap cfg pool (ledger s l) t x u v
  mixed : ∀ c start hub, window = .liquidity c start hub →
    ∀ l x r t, xs = l ++ .invoke x :: r → (SwapIntent.route x.inv.entry.name).isSome = true →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v, AtCall (LiquidityPosted.step cfg c) start s l x t r u v ∧
      Swap cfg (LiquidityPosted.pool c u) (ledger s l) t x u.now v.now
  seeds : ∀ c start venue hub, window = .seeds c start venue hub →
    ∀ l x r t, xs = l ++ .invoke x :: r →
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v, AtCall (SeedPosted.step cfg c) start s l x t r u v ∧ Seed cfg c (ledger s l) t x u v
  ticks : ∀ c start venue hub, window = .twamm c start venue hub →
    ∀ l x r, xs = l ++ .invoke x :: r → x.inv.entry.name = TwammPostconditions.root →
    x.inv.ops ≠ [] ∧ ∃ t u v, Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
      AtCall (TwammPosted.step cfg c) start s l x t r u v ∧
      Tick m o s l r cfg c (ledger s l) t x u v

theorem products {m : NativeScale.Layout n} {o : Record}
    (initial : window.initial s) (report : Continuous cfg window s xs)
    (order : (NativeEffects.trace (NativeSlice.rows o.groups)).filter NativePhysicalTrace.relevant =
      NativeSeriesProof.expected m s xs) :
    Products m o cfg window s xs := by
  constructor
  · exact fun _ _ _ _ => located order
  · exact fun _ _ _ => omitted order
  · rintro pool start hub rfl l x r t cut ran live
    obtain ⟨_,rfl⟩ := initial
    obtain ⟨finish,_,ok⟩ := report.2
    obtain ⟨u,v,a,route,q,pre,hit,post,claim⟩ := SwapPostconditions.each ok _ _ _ _ cut ran live
    exact ⟨u,v,⟨pre,hit,finish,post⟩,a,route,q,claim⟩
  · rintro c start hub rfl l x r t cut isSwap ran live
    obtain ⟨_,rfl⟩ := initial
    obtain ⟨finish,_,ok⟩ := report.2
    obtain ⟨u,v,pre,hit,post,before,after,applied⟩ := ok.each _ _ _ _ cut ran live
    cases applied with
    | @edit z a route actor raw change pick edit =>
      rw [edit.entry] at isSwap
      have absent : (SwapIntent.route route.name).isSome = false := by cases route <;> decide +kernel
      rw [absent] at isSwap
      contradiction
    | @swap final a route q approved fixed price =>
      refine ⟨u,_,⟨pre,hit,finish,post⟩,a,route,q,before.2,after.2,approved,fixed,price,?_⟩
      rw [← before.2,← after.2]
      exact SwapPostconditions.post price
  · rintro c start venue hub rfl l x r t cut ran live
    obtain ⟨_,rfl⟩ := initial
    obtain ⟨finish,_,ok⟩ := report.2
    obtain ⟨u,v,a,route,actor,i,pre,hit,post,claim⟩ := SeedPostconditions.each ok _ _ _ _ cut ran live
    exact ⟨u,v,⟨pre,hit,finish,post⟩,a,route,actor,i,claim⟩
  · rintro c start venue hub rfl l x r cut tick
    obtain ⟨_,rfl⟩ := initial
    obtain ⟨live,_,_,_,_,prior,ran,_⟩ := NativeContinuity.tick_payment report cut tick
    rw [prior.ledger] at ran
    obtain ⟨finish,_,ok,_⟩ := report.2
    obtain ⟨u,v,a,actor,plan,pre,hit,post,claim⟩ := TwammPostconditions.each ok _ _ _ _ cut tick ran live
    obtain ⟨before,after,applied,ordered,positive⟩ := claim
    have recd := TickReconciliation.reconcile ordered
    have word := recd.word.trans (congrArg (TickReconciliation.fills u v (c.now a.ticket)).flatMap
      (TickSettlement.actual c.host))
    have market := (TickSettlement.receipt word applied.effect.ledger).admitted
    rw [before] at market
    refine ⟨live,_,u,v,ran,⟨pre,hit,finish,post⟩,a,actor,plan,before,after,applied,ordered,positive,
      recd,TickSettlement.receipt word ran,market,?_⟩
    rw [← recd.word]
    exact located order cut ran

theorem opening {l r : List (Block p n)} (runs : Runs d s w bs z) (cut : bs = l ++ b :: r) :
    b.scope.window.initial (ledger s (steps l)) := by
  induction l generalizing s w bs with
  | nil =>
    subst bs
    cases runs with
    | cons one _ => exact one.initial
  | cons a l ih =>
    subst bs
    cases runs with
    | cons one rest =>
      rw [show steps (a :: l) = a.steps ++ steps l from rfl,SharedSeries.ledger_append]
      exact ih rest rfl

def policy (s : Ledger.State n) (b : Block p n) : Policy n :=
  ⟨b.scope.network,b.scope.users,b.scope.resolve,approvals s b⟩

theorem length (cert : Certified entries table fs d s w bs z os) : os.length = bs.length := by
  induction cert with
  | nil => rfl
  | cons _ _ ih => simp [ih]

def Intervals (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record) :=
  ∀ l b r, bs = l ++ b :: r →
    let before := ledger s (steps l)
    ∃ u front o back, os = front ++ o :: back ∧ front.length = l.length ∧
      Certified entries table fs d s w l u front ∧
      Interval entries table fs d before u b o ∧
      Certified entries table fs d (ledger before b.steps) b.closing r z back ∧
      Products d.layout o (policy before b) b.scope.window before b.steps

theorem intervals (runs : Runs d s w bs z)
    (report : NativeSeriesProof.Report entries table fs d s w bs z os maximum) :
    Intervals entries table fs d s w bs z os := by
  intro l b r cut
  obtain ⟨u,front,o,back,eq,left,part,right⟩ := NativeSeriesProof.cut report.intervals cut
  refine ⟨u,front,o,back,eq,length left,left,part,right,products (opening runs cut) part.product ?_⟩
  rw [part.shape]
  exact part.order

end SoraSwap.NativeDelegatedPost
