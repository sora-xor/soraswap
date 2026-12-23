/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPosted

/-!
Calculate tick balances directly from ordered calls and replies. A
successful route trades between custody and the vault. A quote never
moves funds. The router receives and forwards equal amounts, so it
does not appear as an intermediate account in the net equation.
-/
namespace SoraSwap.TwammPostconditions

open TwammPosted (Applied Checked Effect Route)
open TwammIndexed (Manager State Ready Due prepare publish)
open TwammReplay (Host Entry Trace transfers)
open TwammOnline (Plan effects routed)
open Accounting (sumFor exact_batch)
open Ledger (Asset debit credit issued destroyed)
open MultiSigner (Step ledger)
open PostedHistory (Policy scan posted)
open AssetPermit (Approval)

variable {n : Nat}

def sold (h : Host n) (coin : Asset) : Entry → Nat
  | (.route side q _,some (.amount _)) => if h.market.asset side = coin then q else 0
  | _ => 0

def bought (h : Host n) (coin : Asset) : Entry → Nat
  | (.route side _ _,some (.amount paid)) => if h.market.asset (!side) = coin then paid else 0
  | _ => 0

def Net (h : Host n) (before after : Ledger.State n) (es : List Entry) :=
  after.supply = before.supply ∧ ∀ coin who,
    let input := (es.map (sold h coin)).sum
    let output := (es.map (bought h coin)).sum
    after.balance coin who + (if who = h.venue.custody then input else 0) +
      (if who = h.venue.vault then output else 0) =
    before.balance coin who + (if who = h.venue.vault then input else 0) +
      (if who = h.venue.custody then output else 0)

variable {h : Host n} {l z : Ledger.State n} {auth : Ledger.Admit n}
  {es : List Entry} {a b : SwapHistory.State n} {x : Entry}

private theorem append (coin : Asset) (f : Ledger.Action n → Nat) (l r : List (Ledger.Op n)) :
    sumFor coin f (l ++ r) = sumFor coin f l + sumFor coin f r := by
  simp [sumFor,List.sum_append]

private theorem same (h : Host n) (coin : Asset) (x : Entry) :
    sumFor coin issued (effects h x) = sumFor coin destroyed (effects h x) := by
  unfold effects
  split
  · simp [transfers,Flows.route,sumFor,issued,destroyed]
  · rfl

private theorem one (h : Host n) (coin : Asset) (who : Fin n) (x : Entry) :
    sumFor coin (debit who) (effects h x) +
      (if who = h.venue.vault then sold h coin x else 0) +
      (if who = h.venue.custody then bought h coin x else 0) =
    sumFor coin (credit who) (effects h x) +
      (if who = h.venue.custody then sold h coin x else 0) +
      (if who = h.venue.vault then bought h coin x else 0) := by
  unfold effects
  split
  · rename_i side q low paid
    by_cases one : h.market.asset side = coin <;>
      by_cases two : h.market.asset (!side) = coin <;>
      simp [transfers,Flows.route,sumFor,sold,bought,debit,credit,one,two] <;> omega
  · rename_i other
    have none : sold h coin x = 0 ∧ bought h coin x = 0 := by
      unfold sold bought
      split
      · exact (other _ _ _ _ rfl).elim
      · exact ⟨rfl,rfl⟩
    simp [none.1,none.2,sumFor]

private theorem count (h : Host n) (coin : Asset) (who : Fin n) (es : List Entry) :
    let ops := es.flatMap (effects h)
    let input := (es.map (sold h coin)).sum
    let output := (es.map (bought h coin)).sum
    sumFor coin issued ops = sumFor coin destroyed ops ∧
    sumFor coin (debit who) ops +
      (if who = h.venue.vault then input else 0) +
      (if who = h.venue.custody then output else 0) =
    sumFor coin (credit who) ops +
      (if who = h.venue.custody then input else 0) +
      (if who = h.venue.vault then output else 0) := by
  induction es with
  | nil => simp [sumFor]
  | cons x xs ih =>
    have eq := one h coin who x
    have issue := same h coin x
    simp only [List.flatMap_cons,append,List.map_cons,List.sum_cons] at *
    have dist (p : Prop) [Decidable p] (a b : Nat) :
        (if p then a + b else 0) = (if p then a else 0) + (if p then b else 0) := by
      by_cases condition : p <;> simp [condition]
    simp only [dist]
    omega

theorem net (ok : Ledger.run auth l (es.flatMap (effects h)) = some z) :
    Net h l z es := by
  constructor
  · funext coin
    have flow := (exact_batch coin h.venue.custody ok).2
    have eq := (count h coin h.venue.custody es).1
    omega
  · intro coin who
    have flow := (exact_batch coin who ok).1
    have eq := (count h coin who es).2
    dsimp only
    omega

private theorem followed {u : Ledger.State n} {xs ys : List (Ledger.Op n)}
    (first : Ledger.run auth l xs = some u) (rest : Ledger.run auth u ys = some z) :
    Ledger.run auth l (xs ++ ys) = some z := by
  induction xs generalizing l with
  | nil => cases first; exact rest
  | cons x xs ih =>
    obtain ⟨m,step,tail⟩ := Option.bind_eq_some_iff.mp first
    rw [List.cons_append,Ledger.run,step]
    exact ih tail

theorem ledgers (ok : Trace h a es (some b)) :
    Ledger.run h.market.auth a.ledger (es.flatMap (effects h)) = some b.ledger := by
  induction es generalizing a with
  | nil => cases ok; rfl
  | cons x xs ih =>
    cases ok with
    | config _ tail | quote _ _ tail => exact ih tail
    | route _ _ moved tail => exact followed moved (ih tail)

private theorem head (ok : Trace h a (x :: es) (some b)) :
    ∃ mid, Trace h a [x] (some mid) ∧ Trace h mid es (some b) := by
  cases ok with
  | config enabled tail => exact ⟨_,.config enabled .done,tail⟩
  | quote read priced tail => exact ⟨_,.quote read priced .done,tail⟩
  | route read priced moved tail => exact ⟨_,.route read priced moved .done,tail⟩

theorem split {left right : List Entry} (ok : Trace h a (left ++ right) (some b)) :
    ∃ mid, Trace h a left (some mid) ∧ Trace h mid right (some b) := by
  induction left generalizing a with
  | nil => exact ⟨a,.done,ok⟩
  | cons x xs ih =>
    rw [List.cons_append] at ok
    obtain ⟨_,single,tail⟩ := head ok
    obtain ⟨_,first,last⟩ := ih tail
    refine ⟨_,?_,last⟩
    cases single with
    | config enabled done => cases done; exact .config enabled first
    | quote read priced done => cases done; exact .quote read priced first
    | route read priced moved done => cases done; exact .route read priced moved first

def Each (h : Host n) (a b : SwapHistory.State n) (es : List Entry) :=
  ∀ left side input minimum paid right,
    es = left ++ (.route side input minimum,some (.amount paid)) :: right →
    ∃ before pool after,
      Trace h a left (some before) ∧ Net h a.ledger before.ledger left ∧
      TwammReplay.Source h before side pool ∧
      SwapExecution.execute pool input minimum true = some (input,paid) ∧
      0 < input ∧ 0 < paid ∧ minimum ≤ paid ∧
      Ledger.run h.market.auth before.ledger (transfers h side input paid) = some after ∧
      Net h before.ledger after [(.route side input minimum,some (.amount paid))] ∧
      Trace h (SwapHistory.swapped before pool input after) right (some b) ∧
      Net h after b.ledger right

theorem eachRoute (ok : Trace h a es (some b)) : Each h a b es := by
  intro left side input minimum paid right eq
  rw [eq] at ok
  obtain ⟨before,first,next⟩ := split ok
  cases next with
  | route read priced moved tail =>
    have amount := SwapArithmetic.accepted priced
    have single := net (h := h) (es := [(.route side input minimum,some (.amount paid))])
      (by simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,effects] using moved)
    exact ⟨before,_,_,first,net (ledgers first),read,priced,
      amount.2.2.2.1,amount.2.2.2.2.2.2.1,amount.2.2.2.2.2.2.2.1,
      moved,single,tail,net (ledgers tail)⟩

theorem length (h : Host n) (es : List Entry) :
    (es.flatMap (effects h)).length = 4 * (es.filter routed).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have contribution : (effects h e).length = if routed e then 4 else 0 := by
      unfold effects
      split
      · rfl
      · rename_i no
        unfold routed
        split
        · exact (no _ _ _ _ rfl).elim
        · rfl
    rw [List.flatMap_cons,List.length_append,ih,contribution,List.filter_cons]
    cases routed e <;> simp <;> omega

variable {d : Policy n} {c : Manager n} {s v : State c} {x : MultiSigner.Call n}
  {approval : Approval n} {route : Route} {actor : Fin n} {act : TwammPosted.Action}
  {p : Plan n} {now : Nat} {ops : List (Ledger.Op n)}

def root := "dlmm_hooks.hook_manager.native_twamm_tick"

theorem named (app : Applied d c s x v approval route actor act) :
    x.inv.entry.name = root ↔ act = .tick := by
  rw [app.entry]
  have fields := app.fields
  cases route <;> cases act <;> simp_all [TwammPosted.Fields,Route.name,root]

def Post (s v : State c) (now : Nat) (ops : List (Ledger.Op n)) (p : Plan n) :=
  prepare s now = .ready p ∧ v.last = now ∧
  ops = p.entries.flatMap (effects c.host) ∧
  ops.length = 4 * (p.entries.filter routed).length ∧
  Net c.host s.ledger v.ledger p.entries

theorem tick (effect : Effect s actor now ops .tick v) :
    ∃ p, Post s v now ops p := by
  have moved := effect.ledger
  cases effect with
  | @tick p after due ok ordered _ =>
    have queue := ordered.trans (TwammOnline.queue ok)
    rw [queue] at moved
    exact ⟨p,ok,TwammIndexed.published_last due p after,queue,by rw [queue,length],net moved⟩

theorem applied (app : Applied d c s x v approval route actor .tick) :
    x.inv.entry.name = root ∧ ∃ p, Post s v (c.now approval.ticket) x.inv.ops p :=
  ⟨(named app).mpr rfl,tick app.effect⟩

structure Ordered (s v : State c) (now : Nat) (ops : List (Ledger.Op n)) (p : Plan n) : Prop where
  post : Post s v now ops p
  replies : p.entries = TwammReplay.calls (TwammOnline.observed c.host s.scan now p) now s.side p.prices
  trace : Trace c.host s.pool p.entries (some v.pool)
  each : Each c.host s.pool v.pool p.entries
  processed : v.processed = (p.entries.filter routed).length
  bound : v.processed ≤ 64
  movements : ops.length = 4 * v.processed
  maximum : ops.length ≤ 256
  initial : Ready c s
  published : v = publish s now p v.ledger

theorem ordered (effect : Effect s actor now ops .tick v) (init : Ready c s) :
    ∃ p, Ordered s v now ops p := by
  cases effect with
  | @tick p after due plan eq moved =>
    have queue := eq.trans (TwammOnline.queue plan)
    have size := (congrArg List.length queue).trans (length _ _)
    rw [eq] at moved
    have valid := TwammIndexed.faithful init plan
    have history := TwammOnline.trace plan valid moved
    have generated := (TwammOnline.generated init.snapshot plan).1
    have count := TwammOnline.processed_count init.snapshot plan
    let book := TwammOnline.observed c.host s.scan now p
    have bound : TwammTick.Projection.processed book now ≤ 64 :=
      Nat.le_trans (TwammTick.count_bound book now).1
        (Nat.le_trans (TwammTick.bounded book now).quota c.quota.2)
    have active : TwammTick.Projection.ready book now = true := by
      obtain ⟨open_,enabled,time⟩ := due
      simp [book,TwammTick.Projection.ready,TwammTick.Projection.due,TwammOnline.observed,
        TwammOnline.opening,State.scan,open_,enabled,time]
    have read : (publish s now p after).processed = (p.entries.filter routed).length := by
      rw [count]
      change (TwammTick.Projection.report book now s.processed).2.2 = _
      rw [TwammTick.Projection.report,active]
      rfl
    have filtered : (p.entries.filter routed).length ≤ 64 := by rw [count]; exact bound
    rw [TwammOnline.queue plan] at moved
    exact ⟨p,⟨plan,TwammIndexed.published_last due p after,queue,size,net moved⟩,
      generated,history,eachRoute history,read,by rw [read]; exact filtered,
      by rw [read,size],by omega,init,rfl⟩

variable {pop : SignerTimeline.Population} {xs : List (Step pop n)} {start final : State c}

theorem each (ok : Checked d c start xs final) :
    ∀ l x r t, xs = l ++ .invoke x :: r → x.inv.entry.name = root →
    Ledger.run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ s v approval actor p,
      scan (TwammPosted.step d c) start (posted start.ledger l) = some s ∧
      TwammPosted.step d c s (PostedHistory.batch x) = some v ∧
      scan (TwammPosted.step d c) v (posted t r) = some final ∧
      s.ledger = ledger start.ledger l ∧ v.ledger = t ∧
      Applied d c s x v approval .tick actor .tick ∧
      Ordered s v (c.now approval.ticket) x.inv.ops p ∧ 0 < v.processed := by
  intro l x r t cut rootName ran active
  obtain ⟨s,v,a,path,actor,i,pre,one,last,before,after,app,_⟩ := ok.each l x r t cut ran active
  have kind := (named app).mp rootName
  subst i
  have fields := app.fields
  have routeTick : path = .tick := by
    cases path <;> simp_all only [TwammPosted.Fields]
  subst path
  obtain ⟨p,proof⟩ := ordered app.effect before.ready
  have nonempty := List.length_pos_iff.mpr active
  rw [proof.movements] at nonempty
  exact ⟨s,v,a,actor,p,pre,one,last,before.ledger,after.ledger,app,proof,by omega⟩

end SoraSwap.TwammPostconditions
