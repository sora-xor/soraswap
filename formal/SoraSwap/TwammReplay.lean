/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPool

/-!
Replay the hook's direct router children. A quote reads the current pool.
A route uses the full-fill pool calculation and the four ledger transfers.
Only the normalized configuration flag, amounts, pool and principal state
are modeled. Assume fixed bindings, scales and host inputs, faithful reads,
representable arithmetic and atomic rollback. See TWAMM_REPLAY.md.
-/
namespace SoraSwap.TwammReplay

open SwapHistory (State Market Snapshot swapped)
open SwapExecution (Pool execute)
open SwapArithmetic.Projection (inputTick outputTick)
open TwammTick.Projection
open TwammPool (size)
open TwammCustody (Ticket Venue)

variable {n : Nat}

structure Host (n : Nat) where
  market : Market n
  venue : Venue n
  config : Option Bool
  read : State n → Bool → Option Pool
  tick : Bool → Nat

/-- The route bit identifies the base or quote entrypoint. The quote bit
    is its input_is_base argument. The same bound router receives all calls. -/
inductive Call where
  | config
  | quote (base : Bool) (input minimum : Nat)
  | route (base : Bool) (input minimum : Nat)
  deriving DecidableEq

inductive Reply where
  | venue (allowed : Bool)
  | amount (paid : Nat)
  deriving DecidableEq

abbrev Entry := Call × Option Reply

def transfers (h : Host n) (d : Bool) (input paid : Nat) :=
  Flows.route (h.market.asset d) (h.market.asset (!d)) h.venue.custody h.venue.router
    h.venue.vault input paid

def dispatch (h : Host n) (a : State n) : Call → Option (State n × Reply)
  | .config => h.config.map fun ok => (a, .venue ok)
  | .quote d q low => do
    let p ← h.read a d
    let (used,paid) ← execute p q low true
    guard (used = q)
    pure (a, .amount paid)
  | .route d q low => do
    let p ← h.read a d
    let (used,paid) ← execute p q low true
    guard (used = q)
    let l ← Ledger.run h.market.auth a.ledger (transfers h d q paid)
    pure (swapped a p q l, .amount paid)

/-- Preserve attempted children up to and including the first failure.
    The trace describes intermediate calls and need never be published. -/
def replay (h : Host n) (a : State n) : List Call → List Entry × Option (State n)
  | [] => ([],some a)
  | c :: cs =>
    match dispatch h a c with
    | none => ([(c,none)],none)
    | some (mid,r) =>
      let later := replay h mid cs
      ((c,some r) :: later.1, later.2)

def commit (h : Host n) (a : State n) (cs : List Call) :=
  (replay h a cs).2.getD a

structure Source (h : Host n) (a : State n) (d : Bool) (p : Pool) : Prop where
  read : h.read a d = some p
  snap : Snapshot h.market a p
  dir : p.cfg.baseInput = d
  src : inputTick p.cfg = h.tick d
  dst : outputTick p.cfg = h.tick (!d)

/-- Independently witnessed child executions. Views do not change the
    state. Each accepted mutation reads its own snapshot, which must have
    the direction and asset scales associated with this entrypoint. -/
inductive Trace (h : Host n) : State n → List Entry → Option (State n) → Prop
  | done {a} : Trace h a [] (some a)
  | failed {a c} (denied : dispatch h a c = none) : Trace h a [(c,none)] none
  | config {a ok xs z} (seen : h.config = some ok) (tail : Trace h a xs z) :
      Trace h a ((.config,some (.venue ok)) :: xs) z
  | quote {a d q low paid p xs z} (source : Source h a d p)
      (ok : execute p q low true = some (q,paid)) (tail : Trace h a xs z) :
      Trace h a ((.quote d q low,some (.amount paid)) :: xs) z
  | route {a d q low paid p l xs z} (source : Source h a d p)
      (ok : execute p q low true = some (q,paid))
      (moved : Ledger.run h.market.auth a.ledger (transfers h d q paid) = some l)
      (tail : Trace h (swapped a p q l) xs z) :
      Trace h a ((.route d q low,some (.amount paid)) :: xs) z

variable {h : Host n} {a mid z : State n} {xs ys : List Entry} {out other : Option (State n)}

theorem reconstruct (t : Trace h a xs out) :
    replay h a (xs.map Prod.fst) = (xs,out) := by
  induction t with
  | done => rfl
  | failed bad => simp [replay,bad]
  | config seen _ ih => simp [replay,dispatch,seen,ih]
  | quote read ok _ ih => simp [replay,dispatch,read.read,ok,guard,ih]
  | route read ok moved _ ih => simp [replay,dispatch,read.read,ok,guard,moved,ih]

/-- Equal ordered calls, including each argument, force all observed
    responses and the entire optional final state, for success or failure. -/
theorem determined (l : Trace h a xs out) (r : Trace h a ys other)
    (same : xs.map Prod.fst = ys.map Prod.fst) :
    xs = ys ∧ out = other := by
  have eq := reconstruct l
  rw [same,reconstruct r] at eq
  exact Prod.mk.inj eq.symm

/-- Even a successful prefix with several mutations must feed the next
    child its own post-state. No fresh opening snapshot may be substituted. -/
theorem continue_from (t : Trace h a xs (some mid)) (more : List Call) :
    replay h a (xs.map Prod.fst ++ more) =
      (xs ++ (replay h mid more).1, (replay h mid more).2) := by
  induction xs generalizing a with
  | nil => cases t; rfl
  | cons x xs ih =>
    cases t with
    | config seen tail => simp [replay,dispatch,seen,ih tail]
    | quote read ok tail => simp [replay,dispatch,read.read,ok,guard,ih tail]
    | route read ok moved tail => simp [replay,dispatch,read.read,ok,guard,moved,ih tail]

/-- Rejection also covers a view, or a route whose pool calculation
    succeeded but whose transfers failed. The suffix is never executed. -/
theorem rollback (t : Trace h a xs (some mid)) {c : Call}
    (bad : dispatch h mid c = none) (more : List Call) :
    let calls := xs.map Prod.fst ++ c :: more
    replay h a calls = (xs ++ [(c,none)],none) ∧ commit h a calls = a := by
  simp only [commit, continue_from t, replay, bad]
  exact ⟨trivial,rfl⟩

/-- Given a successful zero-minimum quote, meeting the threshold and
    completing all four movements are necessary and sufficient for the
    route at that state to succeed. A denial leaves no partial mutation. -/
theorem route_iff {d : Bool} {q low paid : Nat} {p : Pool}
    (source : Source h a d p) (priced : execute p q 0 true = some (q,paid)) :
    dispatch h a (.route d q low) = some (z,.amount paid) ↔
      low ≤ paid ∧ ∃ l, Ledger.run h.market.auth a.ledger (transfers h d q paid) = some l ∧
        z = swapped a p q l := by
  by_cases enough : low ≤ paid
  · have ok := (TwammPool.reprice priced).mpr enough
    cases moved : Ledger.run h.market.auth a.ledger (transfers h d q paid) <;>
      simp [dispatch,source.read,ok,guard,moved,enough,eq_comm]
  · have bad : execute p q low true = none := by
      have no : execute p q low true ≠ some (q,paid) :=
        fun yes => enough ((TwammPool.reprice priced).mp yes)
      simp only [execute, SwapArithmetic.Projection.run] at no priced ⊢
      split at priced
      · split
        · rename_i high
          rw [ite_eq_left high] at no
          exact False.elim (no priced)
        · rfl
      · contradiction
    simp [dispatch,source.read,bad,enough]

/-- Every successful child sequence extends pool accounting even when a
    later child outside that prefix will cause the tick to abort. -/
theorem history (bound : TwammPool.Bound h.market h.venue)
    (t : Trace h a xs (some z)) {start : State n} (prior : SwapHistory.History h.market start a) :
    SwapHistory.History h.market start z := by
  induction xs generalizing a with
  | nil => cases t; exact prior
  | cons x xs ih =>
    cases t with
    | config _ tail | quote _ _ tail => exact ih tail prior
    | route source ok moved tail =>
      apply ih tail
      unfold transfers at moved
      rw [← source.dir,bound.vault] at moved
      exact (SwapHistory.routed prior source.snap ok
        (bound.vault ▸ h.venue.separate) (bound.vault ▸ bound.distinct)
        h.venue.intermediate.symm moved).1

/-! ## From calls and replies to the scheduled book -/

/-- The tick reads the venue once if its on-time scan reaches a routable
    order. Looking at the open scan includes a check that breaks a closed
    scan before that order is handled. Small or marked orders call nobody. -/
def probe (b : Book) (now : Nat) : Bool :=
  now == due b && (batch {b with venue := true} now).any (fun k => sized b k.id)

/-- A quote carries zero minimum. A route carries the order's actual
    threshold. Its returned value is independent until proved below. -/
def slice (b : Book) (now : Nat) (side : Nat → Bool) (paid : Nat → Nat) (k : Pick) :
    List Entry :=
  let d := side k.id
  let q := size b k
  let view : Entry := (.quote d q 0, some (.amount (b.quoted k.id)))
  match action b now k.id with
  | .small | .mark => []
  | .miss => [view]
  | .swap =>
    [view, (.route d q (Twamm.required (b.order k.id) (b.state k.id)), some (.amount (paid k.id)))]

def calls (b : Book) (now : Nat) (side : Nat → Bool) (paid : Nat → Nat) : List Entry :=
  let header : List Entry := if probe b now then [(.config,some (.venue b.venue))] else []
  header ++ (batch b now).flatMap (slice b now side paid)

/-- A lookup condition only. Each selected order has its own current
    row after arbitrary changes to earlier rows. -/
inductive Layout (h : Host n) (b : Book) (side : Nat → Bool) :
    List Pick → TwammCustody.Book h.venue → Prop
  | done {rows} : Layout h b side [] rows
  | next {k : Pick} {rest left right} (t : Ticket h.venue)
      (order : b.order k.id = t.order)
      (src : t.input = h.market.asset (side k.id))
      (dst : t.output = h.market.asset (!(side k.id)))
      (input : h.tick (side k.id) = (b.order k.id).inputTick)
      (output : h.tick (!(side k.id)) = (b.order k.id).outputTick)
      (later : ∀ s, Layout h b side rest (left ++ (t,s) :: right)) :
      Layout h b side (k :: rest) (left ++ (t,b.state k.id) :: right)

variable {b : Book} {now : Nat} {side : Nat → Bool} {paid : Nat → Nat}
  {picks : List Pick} {rows : TwammCustody.Book h.venue}

private theorem body (layout : Layout h b side picks rows)
    (selected : ∀ k ∈ picks, k ∈ batch b now)
    (tr : Trace h a (picks.flatMap (slice b now side paid)) (some z)) :
    (∃ finalRows, TwammPool.Batch h.market h.venue b now picks rows a finalRows z) ∧
    ∀ k ∈ picks, action b now k.id = .swap → paid k.id = b.quoted k.id := by
  induction picks generalizing rows a with
  | nil =>
    cases tr
    exact ⟨⟨_,.done⟩, by simp⟩
  | cons k rest ih =>
    cases layout with
    | @next _ _ left right t order src dst input output later =>
      have more := fun p hp => selected p (List.mem_cons_of_mem _ hp)
      rw [List.flatMap_cons] at tr
      by_cases hit : action b now k.id = .swap
      · simp only [slice,hit,List.cons_append,List.nil_append] at tr
        cases tr with
        | @quote _ _ _ _ _ p _ _ quote priced first =>
          cases first with
          | @route _ _ _ _ _ r l _ _ route accepted moved tail =>
            have same : p = r := Option.some.inj (quote.read.symm.trans route.read)
            subst r
            have minimum := (TwammTick.swap_conditions (selected k List.mem_cons_self) hit).2.2.2
            have value : paid k.id = b.quoted k.id :=
              (Prod.mk.inj (Option.some.inj
                (accepted.symm.trans ((TwammPool.reprice priced).mpr minimum)))).2
            have view : TwammPool.Slice h.market a p b k.id t :=
              ⟨quote.snap,order,by rw [quote.dir]; exact src,by rw [quote.dir]; exact dst,
                quote.src.trans input,quote.dst.trans output,priced⟩
            rw [value] at moved
            obtain ⟨⟨finalRows,batchTail⟩,prices⟩ := ih (later _) more tail
            refine ⟨⟨finalRows,.fill (left := left) (right := right) t p view hit ?_ batchTail⟩,?_⟩
            · rw [src,dst]
              exact moved
            · intro u hu
              rcases List.mem_cons.mp hu with rfl | mem
              · exact fun _ => value
              · exact prices _ mem
      · have tail : Trace h a (rest.flatMap (slice b now side paid)) (some z) := by
          cases act : action b now k.id with
          | small | mark => simpa only [slice,act,List.nil_append] using tr
          | miss =>
            simp only [slice,act,List.cons_append,List.nil_append] at tr
            cases tr with
            | quote _ _ after => exact after
          | swap => exact False.elim (hit act)
        obtain ⟨⟨finalRows,batchTail⟩,prices⟩ :=
          ih (later (skipped b now k.id)) more tail
        refine ⟨⟨finalRows,.skip (left := left) (right := right) t order hit batchTail⟩,?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | mem
        · exact fun yes => False.elim (hit yes)
        · exact prices _ mem

/-- Successful scheduled child observations realize a Batch. Neither a
    separate batch witness nor equality of route and quote is a premise. -/
theorem checked (layout : Layout h b side (batch b now) rows)
    (tr : Trace h a (calls b now side paid) (some z)) :
    (∃ finalRows, TwammPool.Batch h.market h.venue b now (batch b now) rows a finalRows z) ∧
    ∀ k ∈ batch b now, action b now k.id = .swap → paid k.id = b.quoted k.id := by
  apply body layout (fun _ hk => hk)
  unfold calls at tr
  split at tr
  · cases tr with
    | config _ tail => exact tail
  · exact tr

end SoraSwap.TwammReplay
