/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TickReconciliation
import SoraSwap.TwammPostedExamples

/-!
One funded bin and three scheduled orders. The stored ID list
is the reverse of slot order. Two unequal fills use the first tick's quota.
The last order gets a quote below its minimum on the next tick.
All three schedules and both ticks use the indexed execution check.
Admission and the example pool are synthetic.
-/
namespace SoraSwap.TickReconciliationExamples

open TickReconciliation (input output total selection fills)
open TwammPostconditions (Ordered)
open TwammPosted (Action execute)
open TwammIndexed (Manager Ready State)
open TwammPostedExamples (manager start ready)
open SwapIntentExamples (amount received)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def venue : Manager 3 :=
  { manager with
    name := Nat.repr
    identify := fun raw => [7,8,9].find? (fun i => i.repr == raw)
    inverse := by
      intro name i found
      have eq := List.find?_some found
      exact beq_iff_eq.mp eq }

def opening : State venue :=
  ⟨start.pool,start.slots,[],start.ticket,start.side,start.state,0,0,1,0⟩

theorem initial : Ready venue opening :=
  ⟨ready.backed,ready.market,ready.prices,ready.custody,ready.valid,ready.unique,
    ready.owner,ready.status,fun _ mem => nomatch mem⟩

/-- Project the returned state. Every use below proves the step succeeded
    before relying on the state for the next execution. -/
def next (s : State venue) (now : Nat) (ops : List (Ledger.Op 3)) (act : Action) :=
  ((execute s 0 now ops act).map Subtype.val).getD s

private theorem effect {s : State venue} {now : Nat} {ops : List (Ledger.Op 3)} {act : Action}
    (ok : (execute s 0 now ops act).isSome = true) :
    TwammPosted.Effect s 0 now ops act (next s now ops act) := by
  obtain ⟨x,eq⟩ := Option.isSome_iff_exists.mp ok
  rw [next,eq]
  exact x.property

def fund (qty : Nat) : List (Ledger.Op 3) := [⟨10,.transfer 0 2 qty⟩]
def schedule (id qty minimum : Nat) := Action.schedule id qty qty 1 minimum 1 1
def unit := 10^28
def secondPaid := 16 * 10^27
def tail := 25 * 10^26
def first := next opening 0 (fund amount) (schedule 7 amount received)
def second := next first 0 (fund unit) (schedule 8 unit secondPaid)
def booked := next second 0 (fund tail) (schedule 9 tail unit)
def large := Flows.route 10 11 2 0 1 amount received (n := 3)
def small := Flows.route 10 11 2 0 1 unit secondPaid (n := 3)
def ops := large ++ small
def closed := next booked 1 ops .tick
def skipped := next closed 2 [] .tick

theorem funded : Ready venue booked ∧ booked.ids = [9,8,7] ∧
    booked.ledger.balance 10 2 = 2 * amount ∧ booked.ledger.balance 10 0 = 0 := by
  have a : Ready venue first :=
    ((effect (s := opening) (now := 0) (ops := fund amount) (act := schedule 7 amount received)
      rfl).advance initial (Nat.le_refl _)).1
  have b : Ready venue second :=
    ((effect (s := first) (now := 0) (ops := fund unit) (act := schedule 8 unit secondPaid)
      rfl).advance a (Nat.le_refl _)).1
  have c : Ready venue booked :=
    ((effect (s := second) (now := 0) (ops := fund tail) (act := schedule 9 tail unit)
      rfl).advance b (Nat.le_refl _)).1
  exact ⟨c,rfl,rfl,rfl⟩

def plan (s : State venue) (now : Nat) : TwammOnline.Plan 3 :=
  match TwammIndexed.prepare s now with
  | .ready p => p
  | .stopped _ => ⟨s.pool,fun _ => 0,[],[],[],[]⟩

private theorem planned {s : State venue} {now : Nat} {word : List (Ledger.Op 3)}
    (init : Ready venue s) (ok : (execute s 0 now word .tick).isSome = true) :
    Ordered s (next s now word .tick) now word (plan s now) := by
  obtain ⟨p,result⟩ := TwammPostconditions.ordered (effect ok) init
  rw [plan,result.post.1]
  exact result

theorem ordered : Ordered booked closed 1 ops (plan booked 1) :=
  planned funded.1 rfl

def routes : List TwammReplay.Entry :=
  [(.route true amount received,some (.amount received)),
   (.route true unit secondPaid,some (.amount secondPaid))]

theorem exact_fills :
    selection booked 1 = [7,8] ∧ fills booked closed 1 = routes ∧
    closed.processed = 2 ∧ closed.slots.count = 1 ∧
    closed.state 9 = booked.state 9 ∧
    ops = (fills booked closed 1).flatMap (TwammOnline.effects venue.host) := by
  refine ⟨rfl,?_,rfl,rfl,TickReconciliation.unchanged ordered (by decide +kernel),
    (TickReconciliation.paid ordered).1⟩
  rw [TickReconciliation.reconstructed ordered]
  rfl

theorem totals :
    total input booked closed booked.ids = amount + unit ∧
    total output booked closed booked.ids = received + secondPaid ∧
    closed.ledger.balance 10 2 = tail ∧
    closed.ledger.balance 11 2 = received + secondPaid := by
  rw [← TickReconciliation.book ordered input (by simp [input]),
    ← TickReconciliation.book ordered output (by simp [output]),exact_fills.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem balances (r : PoolChanges.Query 3) :
    PoolChanges.Scan (r.read booked.ledger) (r.read closed.ledger)
      (amount + unit : Nat) (received + secondPaid : Nat) := by
  have report := TickReconciliation.scan ordered r
  rw [totals.1,totals.2.1] at report
  exact report

/-- Both routes can be funded in either order. Reversing the batches
    preserves the complete ledger, including every account balance. -/
theorem same_ledger :
    Ledger.run venue.market.auth booked.ledger (small ++ large) = some closed.ledger := by
  let alt := Ledger.commit venue.market.auth booked.ledger (small ++ large)
  have ran : Ledger.run venue.market.auth booked.ledger (small ++ large) = some alt := rfl
  have paid : Ledger.run venue.market.auth booked.ledger ops = some closed.ledger := rfl
  have same : alt.balance = closed.ledger.balance := by
    funext a i
    have perm : (small ++ large).Perm ops := List.perm_append_comm
    have sum (f : Ledger.Action 3 → Nat) :
        Accounting.sumFor a f (small ++ large) = Accounting.sumFor a f ops :=
      (perm.map (fun o : Ledger.Op 3 => if o.asset = a then f o.action else 0)).sum_nat
    have row := (Accounting.exact_batch a i ran).1
    rw [sum,sum] at row
    exact Nat.add_right_cancel (row.trans (Accounting.exact_batch a i paid).1.symm)
  have eq : alt = closed.ledger :=
    congrArg (fun b => Ledger.State.mk alt.policy alt.supply b) same
  exact ran.trans (congrArg some eq)

/-- A ledger-only comparison would accept the permutation. Both the
    executable check and the reconstruction reject it. -/
theorem reversed :
    execute booked 0 1 (small ++ large) .tick = none ∧
    ∀ p, ¬ Ordered booked closed 1 (small ++ large) p := by
  refine ⟨rfl,?_⟩
  intro p bad
  have different : small ++ large ≠ ops := by decide +kernel
  exact different ((TickReconciliation.paid bad).1.trans exact_fills.2.2.2.2.2.symm)

def exchanged : State venue :=
  {closed with state := fun i =>
    if i = 7 then closed.state 8 else if i = 8 then closed.state 7 else closed.state i}

/-- Swapping the two finished rows preserves both aggregate changes
    and every balance. It violates the first order's own input equation. -/
theorem altered :
    total input booked exchanged booked.ids = total input booked closed booked.ids ∧
    total output booked exchanged booked.ids = total output booked closed booked.ids ∧
    exchanged.ledger = closed.ledger ∧
    ∀ word p, ¬ Ordered booked exchanged 1 word p := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro word p bad
  have wrong : (exchanged.state 7).remaining + input (booked.state 7) (exchanged.state 7) ≠
      (booked.state 7).remaining := by decide +kernel
  exact wrong (TickReconciliation.counters bad 7).2.2.1

theorem no_fill : Ordered closed skipped 2 [] (plan closed 2) := by
  have current : Ready venue closed :=
    ((effect (s := booked) (now := 1) (ops := ops) (act := .tick) rfl).advance
      funded.1 (by decide +kernel)).1
  exact planned current rfl

theorem missed :
    selection closed 2 = [9] ∧
    (plan closed 2).entries =
      [(.config,some (.venue true)),(.quote true tail 0,some (.amount (4 * 10^27)))] ∧
    4 * 10^27 < Twamm.required (closed.ticket 9).order (closed.state 9) ∧
    fills closed skipped 2 = [] ∧ (skipped.state 9).skips = 1 ∧
    (skipped.state 9).remaining = tail ∧ skipped.processed = 0 ∧
    total input closed skipped closed.ids = 0 ∧ total output closed skipped closed.ids = 0 ∧
    skipped.ledger = closed.ledger := by
  have zero : skipped.processed = 0 := rfl
  have idle := TickReconciliation.idle no_fill
  exact ⟨rfl,rfl,by decide +kernel,rfl,rfl,rfl,zero,rfl,idle.1.mp zero,(idle.2 zero).2⟩

end SoraSwap.TickReconciliationExamples
