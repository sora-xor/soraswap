/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapHistory
import SoraSwap.TwammHistory

/-!
Compose the hook's scheduled fills with the pool and the router. Each
successful route uses the full-fill quote on its current snapshot. The
unchanged pool plan also determines the recorded reserve and fee deltas.
Skips use the scheduler's observations. We assume authenticated bindings,
the same asset scales, a fixed admission policy, no reentry or outside
movements, representable arithmetic and atomic execution.
-/
namespace SoraSwap.TwammPool

open SwapExecution SwapArithmetic.Projection
open TwammTick.Projection
open TwammCustody (Venue Ticket)
open SwapHistory (Market)

variable {p : Pool} {input paid minimum : Nat}

/-- Recheck a zero-minimum quote at the order's actual threshold. -/
theorem reprice (quote : execute p input 0 true = some (input,paid)) :
    execute p input minimum true = some (input,paid) ↔ minimum ≤ paid := by
  simp only [execute,run] at quote ⊢
  split at quote
  · rename_i guards
    obtain ⟨full,output⟩ := Prod.mk.inj (Option.some.inj quote)
    split
    · rename_i ok
      exact iff_of_true (congrArg some (Prod.ext full output)) (output ▸ ok.2.2.2)
    · rename_i fail
      exact iff_of_false (by simp) (fun h => fail ⟨guards.1, guards.2.1,
        guards.2.2.1, output.symm ▸ h⟩)
  · contradiction

/-- The hook's modeled metering uses the same quantities as the posted
writes in the pool. -/
def filled (p : Pool) (o : Twamm.Order) (s : Twamm.State) (now paid : Nat) : Twamm.State :=
  let q := Twamm.amount o s
  let left := s.remaining - q
  {s with
    remaining := left
    executedIn := s.executedIn + q
    executedOut := s.executedOut + paid
    nextSlot := now + o.interval
    skips := 0
    suspect := false
    status := if left = 0 then .finished else .live
    reserves := s.reserves + deposits p q
    fees := s.fees + fees p q}

theorem receipt {o : Twamm.Order} {s : Twamm.State} (now : Nat)
    (valid : BinIndex.Valid p.ids p.active p.step)
    (inputScale : inputTick p.cfg = o.inputTick) (outputScale : outputTick p.cfg = o.outputTick)
    (ok : execute p (Twamm.amount o s) (Twamm.required o s) true =
      some (Twamm.amount o s,paid)) :
    ∃ r : Twamm.Route o s, r.output = paid ∧
      Twamm.fill o s now r = filled p o s now paid ∧
      (Bins.plan r.bins r.input).reserves = deposits p (Twamm.amount o s) ∧
      (Bins.plan r.bins r.input).fees = fees p (Twamm.amount o s) := by
  have report := execution valid ok
  have aligned := (SwapArithmetic.accepted ok).1
  let q := Twamm.amount o s
  let g := q / inputTick p.cfg
  have size : g * inputTick p.cfg = q := Nat.div_mul_cancel aligned
  have plan : run p.cfg ((keys p q).map p.read) (g * inputTick p.cfg)
      (Twamm.required o s) true = some (q,paid) := by rw [size]; exact ok
  rw [SwapArithmetic.run_refines,List.map_map] at plan
  obtain ⟨⟨u,v⟩,settled,eq⟩ := Option.map_eq_some_iff.mp plan
  have output : v * outputTick p.cfg = paid := (Prod.mk.inj eq).2
  let r : Twamm.Route o s := {
    bins := (keys p q).map p.book
    input := g
    used := u
    paid := v
    same := by
      intro b hb
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ⟨inputScale,outputScale⟩
    size := by rw [← inputScale]; exact size
    accepted := by rw [← outputScale]; exact settled }
  have out : r.output = paid := by
    change v * o.outputTick = paid
    rw [← outputScale,output]
  obtain ⟨_,_,reserves,charge⟩ := IndexedSwap.receipt_totals p.book (keys p q) g
  obtain ⟨inc,_,fee⟩ := SwapExecution.totals report.records report.updates
  have depositsEq : (Bins.plan r.bins r.input).reserves = deposits p q :=
    reserves.symm.trans inc.symm
  have feesEq : (Bins.plan r.bins r.input).fees = fees p q := charge.symm.trans fee.symm
  refine ⟨r,out,?_,depositsEq,feesEq⟩
  simp only [Twamm.fill,filled,out,depositsEq,feesEq,q]

variable {n : Nat} {m : Market n} {v : Venue n} {b : Book} {now : Nat}
  {picks : List Pick} {rows finalRows : TwammCustody.Book v}
  {start a z : SwapHistory.State n}

structure Bound (m : Market n) (v : Venue n) : Prop where
  vault : v.vault = m.vault
  distinct : v.router ≠ v.vault

/-- A slice names a matching ticket, its direction and its asset scales.
The pool cursor, quote and reserves are read after preceding slices. -/
structure Slice (m : Market n) (a : SwapHistory.State n) (p : Pool)
    (b : Book) (id : Nat) (t : Ticket v) : Prop where
  snap : SwapHistory.Snapshot m a p
  order : b.order id = t.order
  src : t.input = m.asset p.cfg.baseInput
  dst : t.output = m.asset (!p.cfg.baseInput)
  inputScale : inputTick p.cfg = (b.order id).inputTick
  outputScale : outputTick p.cfg = (b.order id).outputTick
  quote : let q := Twamm.amount (b.order id) (b.state id)
    execute p q 0 true = some (q,b.quoted id)

def size (b : Book) (pick : Pick) := Twamm.amount (b.order pick.id) (b.state pick.id)

/-- The route has only one ledger admission premise for the entire four
operation trace. A skip requires neither a pool read nor a ledger change. -/
inductive Batch (m : Market n) (v : Venue n) (b : Book) (now : Nat) :
    List Pick → TwammCustody.Book v → SwapHistory.State n →
    TwammCustody.Book v → SwapHistory.State n → Prop where
  | done {rows : TwammCustody.Book v} {a : SwapHistory.State n} : Batch m v b now [] rows a rows a
  | skip {pick : Pick} {rest : List Pick} {left right finalRows : TwammCustody.Book v}
      {a z : SwapHistory.State n} (t : Ticket v)
      (order : b.order pick.id = t.order) (miss : action b now pick.id ≠ .swap)
      (later : Batch m v b now rest (left ++ (t,skipped b now pick.id) :: right) a finalRows z) :
      Batch m v b now (pick :: rest) (left ++ (t,b.state pick.id) :: right) a finalRows z
  | fill {pick : Pick} {rest : List Pick} {left right finalRows : TwammCustody.Book v}
      {a z : SwapHistory.State n} {after : Ledger.State n} (t : Ticket v) (p : Pool)
      (slice : Slice m a p b pick.id t) (hit : action b now pick.id = .swap)
      (commit : Ledger.run m.auth a.ledger
        (Flows.route t.input t.output v.custody v.router v.vault (size b pick) (b.quoted pick.id)) =
          some after)
      (later : Batch m v b now rest
        (left ++ (t,filled p (b.order pick.id) (b.state pick.id) now (b.quoted pick.id)) :: right)
        (SwapHistory.swapped a p (size b pick) after) finalRows z) :
      Batch m v b now (pick :: rest) (left ++ (t,b.state pick.id) :: right) a finalRows z

/-- The same execution realizes both histories. In particular the
hook's receipt does not get to choose an independent list of bins. -/
theorem project (initial : SwapHistory.Sound m start) (prior : SwapHistory.History m start a)
    (bound : Bound m v) (selected : ∀ k ∈ picks, k ∈ batch b now)
    (steps : Batch m v b now picks rows a finalRows z) :
    SwapHistory.History m start z ∧
    TwammTick.Execute b now v picks rows a.ledger finalRows z.ledger := by
  induction steps with
  | done => exact ⟨prior, .done⟩
  | skip t order miss _ ih =>
    obtain ⟨pool,tail⟩ := ih prior (fun k hk => selected k (List.mem_cons_of_mem _ hk))
    exact ⟨pool, .next (auth := m.auth) t order rfl (.skip miss) rfl tail⟩
  | @fill pick rest left right finalRows a z after t p slice hit commit _ ih =>
    have minimum := (TwammTick.swap_conditions (selected _ List.mem_cons_self) hit).2.2.2
    have ok := (reprice slice.quote).mpr minimum
    obtain ⟨r,out,filledEq,_,_⟩ := receipt now
      (SwapHistory.links (SwapHistory.preserved initial prior).1 slice.snap)
      slice.inputScale slice.outputScale ok
    have route := commit
    rw [slice.src, slice.dst, bound.vault] at route
    have run := SwapHistory.routed prior slice.snap ok
      (bound.vault ▸ v.separate) (bound.vault ▸ bound.distinct) v.intermediate.symm route
    obtain ⟨pool,tail⟩ := ih run.1 (fun k hk => selected k (List.mem_cons_of_mem _ hk))
    refine ⟨pool, .next (auth := m.auth) (mid := after) t slice.order rfl (.route hit r) ?_ ?_⟩
    · rw [out]
      exact commit
    · rw [filledEq]
      exact tail

private theorem combined {l r : Ledger.State n}
    (steps : TwammTick.Execute b now v picks rows l finalRows r) (asset : Ledger.Asset) :
    r.balance asset v.custody + r.balance asset v.vault =
    l.balance asset v.custody + l.balance asset v.vault := by
  induction steps with
  | done => rfl
  | next t _ _ outcome admitted _ ih =>
    rw [ih]
    have hook := (Accounting.exact_batch asset v.custody admitted).1
    have vault := (Accounting.exact_batch asset v.vault admitted).1
    cases outcome <;>
      simp [TwammCustody.movements, Flows.route, Accounting.sumFor, Ledger.debit, Ledger.credit,
        v.separate, v.separate.symm] at hook vault <;> omega

/-- For each asset the pool's reserve and fee pots plus the hook's obligations
are conserved together, regardless of the directions or order of the slices.
Preexisting balances in both custody accounts stay outside that equality. -/
theorem conservation {origin : Ledger.State n}
    (sound : SwapHistory.Sound m a) (bound : Bound m v) (snap : TwammTick.Snapshot b)
    (prior : TwammCustody.History v origin rows a.ledger)
    (steps : Batch m v b now (batch b now) rows a finalRows z) (side : Bool) :
    let asset := m.asset side
    let before := SwapHistory.book m.keys a.inventory side
    let after := SwapHistory.book m.keys z.inventory side
    BinLedger.assets after + TwammCustody.owed asset finalRows =
      BinLedger.assets before + TwammCustody.owed asset rows ∧
    m.initial.balance asset m.vault * BinFees.scale + BinLedger.obligations after ≤
      z.ledger.balance asset m.vault * BinFees.scale ∧
    z.ledger.balance asset v.custody =
      origin.balance asset v.custody + TwammCustody.owed asset finalRows ∧
    z.ledger.supply asset = a.ledger.supply asset ∧
    ∀ i, i ≠ v.custody → i ≠ v.vault → z.ledger.balance asset i = a.ledger.balance asset i := by
  obtain ⟨pool,tick⟩ := project sound .first bound (fun _ h => h) steps
  have eq := combined tick (m.asset side)
  rw [bound.vault] at eq
  have opening := (TwammCustody.custody prior (m.asset side)).1
  have closing := (TwammTick.custody snap prior tick (m.asset side)).1
  have initial := (SwapHistory.custody sound .first side).1
  obtain ⟨balance,solvent,_⟩ := SwapHistory.custody sound pool side
  rw [initial,balance,opening,closing] at eq
  exact ⟨by omega,solvent,closing,(SwapHistory.preserved sound pool).2.2.1 _,
    TwammHistory.tick_balance tick _⟩

/-- On the common post-state, both the next swap and an authenticated
exit of every ticket have their accounting preconditions. -/
theorem exit {origin : Ledger.State n} {auth : Ledger.Admit n}
    (sound : SwapHistory.Sound m a) (bound : Bound m v) (snap : TwammTick.Snapshot b)
    (prior : TwammCustody.History v origin rows a.ledger)
    (steps : Batch m v b now (batch b now) rows a finalRows z) :
    SwapHistory.Sound m z ∧
    (TwammHistory.Granted auth z.ledger (finalRows.flatMap TwammHistory.payouts) ↔
      ∃ final, Ledger.run auth z.ledger (finalRows.flatMap TwammHistory.payouts) = some final ∧
        TwammHistory.Settled origin finalRows final) := by
  obtain ⟨pool,tick⟩ := project sound .first bound (fun _ h => h) steps
  exact ⟨(SwapHistory.preserved sound pool).1,TwammHistory.exit_after_tick snap prior tick⟩

def Eligible (m : Market n) (t : Ticket v) : Prop :=
  t.owner ≠ m.vault ∧ (∃ side, t.input = m.asset side) ∧ (∃ side, t.output = m.asset side)

theorem tickets (steps : Batch m v b now picks rows a finalRows z) :
    finalRows.map Prod.fst = rows.map Prod.fst := by
  induction steps with
  | done => rfl
  | skip _ _ _ _ ih | fill _ _ _ _ _ _ ih =>
    rw [ih]
    simp

private def External (m : Market n) (op : Ledger.Op n) : Prop :=
  ∃ side x y q, x ≠ m.vault ∧ y ≠ m.vault ∧
    op = ⟨m.asset side,.transfer x y q⟩

private theorem payout_frame (bound : Bound m v)
    (safe : ∀ t ∈ rows.map Prod.fst, Eligible m t) :
    ∀ op ∈ rows.flatMap TwammHistory.payouts, External m op := by
  intro op member
  obtain ⟨r,mem,paid⟩ := List.mem_flatMap.mp member
  obtain ⟨outside,⟨src,assetIn⟩,⟨dst,assetOut⟩⟩ :=
    safe r.1 (List.mem_map_of_mem mem)
  have custody : v.custody ≠ m.vault := bound.vault ▸ v.separate
  rcases List.mem_append.mp paid with refund | claim
  · unfold TwammHistory.refund at refund
    split at refund
    · exact ⟨src,v.custody,r.1.owner,_,custody,outside,by
        rw [List.mem_singleton.mp refund,assetIn]⟩
    · contradiction
  · unfold TwammHistory.claim at claim
    split at claim
    · exact ⟨dst,v.custody,r.1.owner,_,custody,outside,by
        rw [List.mem_singleton.mp claim,assetOut]⟩
    · contradiction

private theorem frame {ops : List (Ledger.Op n)} {final : Ledger.State n}
    (prior : SwapHistory.History m start a)
    (outside : ∀ op ∈ ops, External m op)
    (run : Ledger.run m.auth a.ledger ops = some final) :
    SwapHistory.History m start {a with ledger := final} := by
  induction ops generalizing a with
  | nil =>
    cases Option.some.inj run
    exact prior
  | cons op ops ih =>
    obtain ⟨side,x,y,q,src,dst,rfl⟩ := outside op List.mem_cons_self
    obtain ⟨middle,paid,rest⟩ := Option.bind_eq_some_iff.mp run
    exact ih (a := {a with ledger := middle}) (.outside side prior src dst paid)
      (fun o mem => outside o (List.mem_cons_of_mem _ mem)) rest

/-- If every ticket belongs to the pair and no owner is the pool vault,
the approved exit leaves the LP book funded even after the last payment. -/
theorem exit_with_pool {origin : Ledger.State n}
    (sound : SwapHistory.Sound m a) (bound : Bound m v) (snap : TwammTick.Snapshot b)
    (prior : TwammCustody.History v origin rows a.ledger)
    (safe : ∀ t ∈ rows.map Prod.fst, Eligible m t)
    (steps : Batch m v b now (batch b now) rows a finalRows z) :
    TwammHistory.Granted m.auth z.ledger (finalRows.flatMap TwammHistory.payouts) ↔
      ∃ final, Ledger.run m.auth z.ledger (finalRows.flatMap TwammHistory.payouts) = some final ∧
        TwammHistory.Settled origin finalRows final ∧
        SwapHistory.History m a {z with ledger := final} ∧
        SwapHistory.Sound m {z with ledger := final} := by
  rw [(exit sound bound snap prior steps).2]
  constructor
  · rintro ⟨final,run,paid⟩
    have pool := (project sound .first bound (fun _ h => h) steps).1
    have finished := frame pool (payout_frame bound (by rw [tickets steps]; exact safe)) run
    exact ⟨final,run,paid,finished,(SwapHistory.preserved sound finished).1⟩
  · rintro ⟨final,run,paid,_⟩
    exact ⟨final,run,paid⟩

end SoraSwap.TwammPool
