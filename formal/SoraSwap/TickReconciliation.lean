/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPostconditions
import SoraSwap.PoolChanges

/-!
Recover the routed calls of a committed tick from the opening scan,
the venue decision and the published order counters. Neither the route
replies nor a list of fills is an input to the reconstruction.
-/
namespace SoraSwap.TickReconciliation
open TwammTick.Projection (Book Pick batch skipped)
open TwammOnline (Plan Write extend walk routed effects opening)
open TwammReplay (Entry Host Trace)
open TwammIndexed (Manager State)
open TwammPostconditions (Ordered)
open PoolChanges (Query Scan bounded)

variable {n : Nat} {c : Manager n} {s v : State c} {now : Nat}
  {p : Plan n} {ops : List (Ledger.Op n)}

/-- Each executed counter is cumulative. Prove monotonicity separately
    so that a negative change cannot be concealed by Nat subtraction. -/
def input (before after : Twamm.State) := after.executedIn - before.executedIn

def output (before after : Twamm.State) := after.executedOut - before.executedOut

def Recorded (o : Twamm.Order) (before after : Twamm.State) : Prop :=
  before.executedIn ≤ after.executedIn ∧ before.executedOut ≤ after.executedOut ∧
  after.remaining + input before after = before.remaining ∧
  after.claimed = before.claimed ∧ after.refunded = before.refunded ∧
  ((input before after = 0 ∧ output before after = 0) ∨
   (input before after = Twamm.amount o before ∧ 0 < input before after ∧
    0 < output before after ∧ Twamm.required o before ≤ output before after))

def readFill (b : Book) (side : Nat → Bool) (w : Write) : Option Entry :=
  let before := b.state w.1
  let paid := output before w.2
  if 0 < paid then
    some (.route (side w.1) (input before w.2) (Twamm.required (b.order w.1) before),
          some (.amount paid))
  else none

def Written (b : Book) (side : Nat → Bool) (p : Plan n) : Prop :=
  p.writes.filterMap (readFill b side) = p.entries.filter routed ∧
  ∀ w ∈ p.writes, Recorded (b.order w.1) (b.state w.1) w.2

private theorem quiet (b : Book) (id : Nat) (side : Nat → Bool) {t : Twamm.State}
    (same : t.executedIn = (b.state id).executedIn ∧ t.executedOut = (b.state id).executedOut ∧
      t.remaining = (b.state id).remaining ∧ t.claimed = (b.state id).claimed ∧
      t.refunded = (b.state id).refunded) :
    readFill b side (id,t) = none ∧ Recorded (b.order id) (b.state id) t := by
  simp [readFill,Recorded,input,output,same.1,same.2.1,same.2.2.1,same.2.2.2.1,same.2.2.2.2]

private theorem prepend {b : Book} {side : Nat → Bool} {w : Write}
    {es : List Entry} {moves reads} (rest : Written b side p)
    (head : (readFill b side w).toList = es.filter routed)
    (record : Recorded (b.order w.1) (b.state w.1) w.2) :
    Written b side (extend es moves reads [w] p) := by
  constructor
  · simp only [extend,List.filter_append,List.cons_append,List.nil_append,← head,← rest.1]
    cases h : readFill b side w <;> simp [h]
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact record
    · exact rest.2 x later

private theorem walked {h : Host n} {allow : TwammOnline.Gate n} {b : Book}
    {side : Nat → Bool} {a : SwapHistory.State n} {q : TwammOnline.Prices} {picks : List Pick}
    (ok : walk h allow b now side a q picks = .ready p) : Written b side p := by
  induction picks generalizing a q p with
  | nil =>
    simp [walk] at ok
    subst p
    exact ⟨rfl,fun _ mem => nomatch mem⟩
  | cons k ks ih =>
    simp only [walk] at ok
    split at ok
    · obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
      have kept := quiet b k.id side (t := skipped b now k.id) ⟨rfl,rfl,rfl,rfl,rfl⟩
      exact prepend (ih step) (by rw [kept.1]; rfl) kept.2
    · split at ok
      · contradiction
      · rename_i pool paid price
        split at ok
        · obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
          have kept := quiet b k.id side
            (t := skipped {b with quoted := TwammOnline.setPrice q k.id paid} now k.id)
            ⟨rfl,rfl,rfl,rfl,rfl⟩
          exact prepend (ih step) (by rw [kept.1]; rfl) kept.2
        · rename_i enough
          split at ok
          · obtain ⟨_,step,rfl⟩ := TwammOnline.extended ok
            have amounts := SwapArithmetic.accepted (TwammOnline.priced price)
            have pos : 0 < paid := amounts.2.2.2.2.2.2.1
            have positive : 0 < Twamm.amount (b.order k.id) (b.state k.id) := amounts.2.2.2.1
            have minimum : Twamm.required (b.order k.id) (b.state k.id) ≤ paid :=
              Nat.le_of_not_gt enough
            apply prepend (ih step)
            · simp [readFill,TwammPool.filled,input,output,pos,List.filter_cons,
                routed,TwammOnline.quote,TwammOnline.route,TwammOnline.limit,TwammPool.size]
            · have cap : Twamm.amount (b.order k.id) (b.state k.id) ≤ (b.state k.id).remaining :=
                Nat.min_le_left _ _
              simp [Recorded,TwammPool.filled,input,output,positive,pos,minimum,Nat.sub_add_cancel cap]
          · contradiction

/-- Scan order, including skips. No fill list, prices or writes are supplied. -/
def selection (s : State c) (now : Nat) :=
  (batch (opening c.host s.scan now) now).map Pick.id

def fills (s v : State c) (now : Nat) :=
  (selection s now).filterMap fun i => readFill s.scan s.side (i,v.state i)

theorem selected (ok : Ordered s v now ops p) :
    p.writes.map Prod.fst = selection s now ∧ Written s.scan s.side p := by
  obtain ⟨t,step,rfl,_⟩ := TwammOnline.prepared ok.post.1
  have snap : TwammTick.Snapshot (opening c.host s.scan now) :=
    TwammOnline.snapshot ok.initial.snapshot c.host now (fun _ => 0)
  have report := TwammOnline.schedule step (TwammTick.at_most_once snap now).1
  have result : Written s.scan s.side t := by exact (walked step : Written (opening c.host s.scan now) s.side t)
  refine ⟨report.written,?_,result.2⟩
  simp only [extend,List.nil_append,result.1,List.filter_append]
  unfold TwammOnline.header
  split <;> rfl

theorem written (ok : Ordered s v now ops p) {w : Write} (mem : w ∈ p.writes) :
    v.state w.1 = w.2 := by
  have same := congrArg (fun z : State c => z.state w.1) ok.published
  change v.state w.1 = (p.writes.lookup w.1).getD (s.state w.1) at same
  have found := TwammOnline.lookup (TwammIndexed.selected ok.initial ok.post.1).1
    (id := w.1) (s := w.2) mem
  rw [same,found]
  rfl

theorem unchanged (ok : Ordered s v now ops p) {i : Nat} (miss : i ∉ selection s now) :
    v.state i = s.state i := by
  rw [← (selected ok).1] at miss
  have same := congrArg (fun z : State c => z.state i) ok.published
  change v.state i = (p.writes.lookup i).getD (s.state i) at same
  rw [same,TwammIndexed.absent miss]
  rfl

theorem counters (ok : Ordered s v now ops p) (i : Nat) :
    Recorded (s.ticket i).order (s.state i) (v.state i) := by
  by_cases mem : i ∈ selection s now
  · rw [← (selected ok).1] at mem
    obtain ⟨w,hit,rfl⟩ := List.mem_map.mp mem
    rw [written ok hit]
    exact (selected ok).2.2 w hit
  · rw [unchanged ok mem]
    exact (quiet s.scan i s.side (t := s.state i) ⟨rfl,rfl,rfl,rfl,rfl⟩).2

theorem reconstructed (ok : Ordered s v now ops p) :
    fills s v now = p.entries.filter routed := by
  obtain ⟨order,word,_⟩ := selected ok
  have eq : (p.writes.map Prod.fst).map (fun i => (i,v.state i)) = p.writes := by
    rw [List.map_map]
    calc
      _ = p.writes.map id := by
        apply List.map_congr_left
        intro w hit
        exact Prod.ext rfl (written ok hit)
      _ = _ := List.map_id _
  unfold fills
  rw [← order,← word]
  have composed := congrArg (List.filterMap (readFill s.scan s.side)) eq
  rw [List.filterMap_map] at composed
  exact composed

private theorem movements (h : Host n) (es : List Entry) :
    (es.filter routed).flatMap (effects h) = es.flatMap (effects h) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.filter_cons,List.flatMap_cons]
    split
    · rw [List.flatMap_cons,ih]
    · rename_i miss
      have silent : effects h e = [] := by
        unfold effects
        split
        · exact (miss rfl).elim
        · rfl
      rw [silent,List.nil_append,ih]

theorem paid (ok : Ordered s v now ops p) :
    ops = (fills s v now).flatMap (effects c.host) ∧
    Ledger.run c.host.market.auth s.ledger ((fills s v now).flatMap (effects c.host)) =
      some v.ledger := by
  rw [reconstructed ok,movements]
  exact ⟨ok.post.2.2.1,TwammPostconditions.ledgers ok.trace⟩

def total (counter : Twamm.State → Twamm.State → Nat) (s v : State c) (ids : List Nat) : Nat :=
  (ids.map fun i => counter (s.state i) (v.state i)).sum

/-- Split the actual ledger run at each selected order. The remaining
    delta and both executed deltas in Scan.fill come from that same row. -/
private theorem accumulate (ok : Ordered s v now ops p) (r : Query n)
    (ids : List Nat) {a : Ledger.State n} {start x y : Int}
    (prior : Scan start (r.read a) x y)
    (run : Ledger.run c.host.market.auth a
      ((ids.filterMap fun i => readFill s.scan s.side (i,v.state i)).flatMap (effects c.host)) =
      some v.ledger) :
    Scan start (r.read v.ledger) (x + total input s v ids) (y + total output s v ids) := by
  induction ids generalizing a x y with
  | nil =>
    change some a = some v.ledger at run
    cases Option.some.inj run
    simpa [total] using prior
  | cons i ids ih =>
    let q := input (s.state i) (v.state i)
    let w := output (s.state i) (v.state i)
    have head (f : Twamm.State → Twamm.State → Nat) :
        total f s v (i::ids) = f (s.state i) (v.state i) + total f s v ids := by
      simp [total]
    rw [head,head,Int.natCast_add,Int.natCast_add,← Int.add_assoc,← Int.add_assoc]
    obtain ⟨_,_,rem,_,_,silent | fill⟩ := counters ok i
    · have none : readFill s.scan s.side (i,v.state i) = none := by
        simp [readFill,show s.scan.state i = s.state i from rfl,silent.2]
      simp only [List.filterMap_cons,none] at run
      simp only [silent.1,silent.2,Int.natCast_zero,Int.add_zero]
      exact ih (.skip prior rfl) run
    · have pos : 0 < w := fill.2.2.1
      have hit : readFill s.scan s.side (i,v.state i) =
          some (.route (s.side i) q (Twamm.required (s.ticket i).order (s.state i)),
            some (.amount w)) := ite_eq_left pos
      simp only [List.filterMap_cons,hit,List.flatMap_cons] at run
      obtain ⟨mid,step,tail⟩ := TwammOnline.split_run run
      let h := c.host
      let outer : PoolChanges.Pair n := ⟨h.venue.custody,h.venue.router,
        h.market.asset (s.side i),h.market.asset (!s.side i)⟩
      let pool : PoolChanges.Pair n := { outer with src := h.venue.router, dst := h.venue.vault }
      have row := (PoolChanges.router_paid (outer := outer) (pool := pool)
        (u := q) (w := w) step r).1
      have bound := PoolChanges.router_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _) row
      have next : Scan start (r.read mid) (x + q) (y + w) :=
        .fill (amount := q) (remaining := (v.state i).remaining - ((s.state i).remaining : Int))
          prior ⟨rfl,by omega,by change (v.state i).remaining + q = _ at rem; omega⟩ bound
      exact ih next tail

theorem known (ok : Ordered s v now ops p) :
    (selection s now).Nodup ∧ ∀ i ∈ selection s now, i ∈ s.ids := by
  rw [← (selected ok).1]
  have good := TwammIndexed.selected ok.initial ok.post.1
  exact ⟨good.1,fun i hit => ok.initial.known (good.2 i hit)⟩

/-- Even if registration order differs from scan order, summing the
    differences over the complete registered book gives the same totals. -/
theorem book (ok : Ordered s v now ops p) (f : Twamm.State → Twamm.State → Nat)
    (zero : ∀ a, f a a = 0) :
    total f s v (selection s now) = total f s v s.ids := by
  let take := fun i => decide (i ∈ selection s now)
  have perm : (selection s now).Perm (s.ids.filter take) := by
    apply (List.perm_ext_iff_of_nodup (known ok).1
      (ok.initial.unique.sublist List.filter_sublist)).mpr
    intro i
    simp only [List.mem_filter,take,decide_eq_true_eq]
    exact ⟨fun hit => ⟨(known ok).2 i hit,hit⟩,And.right⟩
  have sum (ids : List Nat) : total f s v (ids.filter take) = total f s v ids := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      by_cases hit : i ∈ selection s now
      · simpa [total,List.filter_cons,take,hit] using ih
      · simpa [total,List.filter_cons,take,hit,unchanged ok hit,zero] using ih
  exact (perm.map (fun i => f (s.state i) (v.state i))).sum_nat.trans (sum s.ids)

theorem scan (ok : Ordered s v now ops p) (r : Query n) :
    Scan (r.read s.ledger) (r.read v.ledger) (total input s v s.ids) (total output s v s.ids) := by
  have all := accumulate ok r (selection s now) (a := s.ledger) .empty (paid ok).2
  rw [book ok input (by simp [input]),book ok output (by simp [output])] at all
  simpa using all

theorem idle (ok : Ordered s v now ops p) :
    (v.processed = 0 ↔ total output s v s.ids = 0) ∧
    (v.processed = 0 → ops = [] ∧ v.ledger = s.ledger) := by
  have noFill : v.processed = 0 ↔ fills s v now = [] := by
    rw [ok.processed,reconstructed ok,List.length_eq_zero_iff]
  constructor
  · rw [noFill,← book ok output (by simp [output])]
    unfold fills
    generalize selection s now = ids
    induction ids with
    | nil => simp [total]
    | cons i ids ih =>
      have zero : readFill s.scan s.side (i,v.state i) = none ↔ output (s.state i) (v.state i) = 0 := by
        simp [readFill,show s.scan.state i = s.state i from rfl]
      simp only [List.filterMap_eq_nil_iff] at ih ⊢
      simp [total] at ih ⊢
      rw [zero,ih]
  · intro zero
    obtain ⟨word,run⟩ := paid ok
    rw [noFill.mp zero] at word run
    exact ⟨word,(Option.some.inj run).symm⟩

/-- Two committed ticks with the same published order states, starting
    from the same book at the same time, cannot differ in routed calls
    or add, omit, permute or replace an observable movement. -/
theorem unique (ok : Ordered s v now ops p)
    {v' : State c} {ops' : List (Ledger.Op n)} {p' : Plan n}
    (other : Ordered s v' now ops' p') (rows : v.state = v'.state) :
    p.entries.filter routed = p'.entries.filter routed ∧ ops = ops' ∧ v.ledger = v'.ledger := by
  have same : fills s v now = fills s v' now := by unfold fills; rw [rows]
  have run := (paid ok).2
  rw [same,(paid other).2] at run
  rw [← reconstructed ok,← reconstructed other,(paid ok).1,(paid other).1,same]
  exact ⟨rfl,rfl,(Option.some.inj run).symm⟩

structure Reconciled (s v : State c) (now : Nat) (ops : List (Ledger.Op n)) (p : Plan n) : Prop where
  order : p.writes.map Prod.fst = selection s now
  distinct : (selection s now).Nodup
  registered : ∀ i ∈ selection s now, i ∈ s.ids
  untouched : ∀ i ∉ selection s now, v.state i = s.state i
  recorded : ∀ i, Recorded (s.ticket i).order (s.state i) (v.state i)
  routes : fills s v now = p.entries.filter routed
  count : v.processed = (fills s v now).length
  word : ops = (fills s v now).flatMap (effects c.host)
  net : TwammPostconditions.Net c.host s.ledger v.ledger (fills s v now)
  coverage : ∀ r : Query n, Scan (r.read s.ledger) (r.read v.ledger)
    (total input s v s.ids) (total output s v s.ids)
  bound : ∀ r : Query n, bounded (total input s v s.ids) (total output s v s.ids)
    (r.read v.ledger - r.read s.ledger)
  empty : v.processed = 0 ↔ total output s v s.ids = 0
  quiet : v.processed = 0 → ops = [] ∧ v.ledger = s.ledger

theorem reconcile (ok : Ordered s v now ops p) : Reconciled s v now ops p :=
  ⟨(selected ok).1,(known ok).1,(known ok).2,fun _ => unchanged ok,counters ok,
   reconstructed ok,by rw [reconstructed ok,ok.processed],(paid ok).1,
   TwammPostconditions.net (paid ok).2,scan ok,fun r => (PoolChanges.tick_bound (scan ok r)).1,
   (idle ok).1,(idle ok).2⟩

end SoraSwap.TickReconciliation
