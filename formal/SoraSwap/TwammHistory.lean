/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammTick

/-!
Owner balances and constructive exit from an arbitrary TWAMM history.
The rows, routes and ledger have TwammCustody's assumptions. Cancellation
and claim also require authenticated owners, correct slot release and
admission of each payout by the host. No scheduler progress is required.
-/
namespace SoraSwap.TwammHistory

open Twamm TwammCustody

variable {n : Nat} {v : Venue n} {start before after : Ledger.State n}
  {book left right : Book v} {p : Ticket v} {s t : State} {event : Event}
  {auth : Ledger.Admit n} {ops : List (Ledger.Op n)}

abbrev Row (v : Venue n) := Ticket v × State

/-- Input that has been routed or is still in custody for this owner. -/
def committed (a : Ledger.Asset) (i : Fin n) (r : Row v) :=
  if r.1.owner = i ∧ r.1.input = a then r.2.executedIn + r.2.remaining else 0

def collected (a : Ledger.Asset) (i : Fin n) (r : Row v) :=
  if r.1.owner = i ∧ r.1.output = a then r.2.claimed else 0

private theorem change_user (a : Ledger.Asset) (i : Fin n) (outside : i ≠ v.custody)
    (external : i ≠ v.vault) (sound : Sound p.order s)
    (step : Step p.order s event t)
    (h : Ledger.run auth before (movements p event) = some after) :
    after.balance a i + committed a i (p,t) + collected a i (p,s) =
      before.balance a i + committed a i (p,s) + collected a i (p,t) := by
  obtain ⟨bal, _⟩ := Accounting.exact_batch a i h
  have claims := sound.claims
  cases step with
  | routed =>
    have le : amount p.order s ≤ s.remaining := Nat.min_le_left _ _
    simp [movements, Flows.route, Accounting.sumFor, Ledger.debit, Ledger.credit,
      outside, external] at bal
    simp only [committed, collected, fill]
    split <;> omega
  | skipped =>
    simp [movements, Ledger.run] at h
    subst after
    rfl
  | close | claim =>
    simp [movements, Accounting.sumFor, Ledger.debit, Ledger.credit, outside] at bal
    by_cases owner : p.owner = i
    · subst i
      simp [committed, collected] at bal ⊢
      by_cases hin : p.input = a <;> by_cases hout : p.output = a <;>
        simp only [hin, hout, ite_true, ite_false] at bal ⊢ <;> omega
    · simp [committed, collected, owner, Ne.symm owner] at bal ⊢
      omega

/-- One equality for every asset and every account outside custody and the
    pool vault. Opposing trades and repeated orders by the same owner are
    included. The intermediate router's transfers cancel, even for an owner
    who also acts as router. -/
theorem user_balance (history : History v start book after) (a : Ledger.Asset) (i : Fin n)
    (outside : i ≠ v.custody) (external : i ≠ v.vault) :
    after.balance a i + (book.map (committed a i)).sum =
      start.balance a i + (book.map (collected a i)).sum := by
  induction history with
  | empty => rfl
  | schedule p _ commit ih =>
    have bal := (Accounting.exact_batch a i commit).1
    by_cases owner : p.owner = i
    · subst i
      simp [fund, Accounting.sumFor, Ledger.debit, Ledger.credit, outside,
        committed, collected, initial] at bal ⊢
      omega
    · simp [fund, Accounting.sumFor, Ledger.debit, Ledger.credit, outside,
        committed, collected, initial, owner, Ne.symm owner] at bal ⊢
      omega
  | @update left right p s t event before after auth prior step commit ih =>
    obtain ⟨_, _, _, schedule⟩ := p.admitted
    have sound : Sound p.order s := (accounting schedule (order_history prior (p,s) (by simp))).1
    have delta := change_user a i outside external sound step commit
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    omega

private def transfer (op : Ledger.Op n) : Prop :=
  match op.action with
  | .transfer .. => True
  | _ => False

private theorem absent_batch (a : Ledger.Asset) (absent : after.policy a = .absent)
    (only : ∀ op ∈ ops, transfer op) (ok : Ledger.run auth before ops = some after) :
    before.policy a = .absent ∧ after.balance a = before.balance a := by
  induction ops generalizing before with
  | nil =>
    simp [Ledger.run] at ok
    subst after
    exact ⟨absent, rfl⟩
  | cons op ops ih =>
    cases h : Ledger.step auth before op with
    | none => simp [Ledger.run, h] at ok
    | some mid =>
      obtain ⟨pre, eq⟩ := ih (fun op m => only op (List.mem_cons_of_mem _ m))
        (by simpa [Ledger.run, h] using ok : Ledger.run auth mid ops = some after)
      by_cases same : a = op.asset
      · have isTransfer := only op List.mem_cons_self
        rcases op with ⟨asset, act⟩
        change a = asset at same
        subst asset
        cases act <;> simp [transfer] at isTransfer
        have bad := (Ledger.transfer_policy h).symm.trans pre
        simp [Ledger.step, Ledger.allowed, bad] at h
      · obtain ⟨pol, _, bal⟩ := Ledger.frame h a same
        exact ⟨pol.symm.trans pre, eq.trans bal⟩

private theorem absent_history (history : History v start book after)
    (a : Ledger.Asset) (absent : after.policy a = .absent) :
    after.balance a = start.balance a := by
  induction history with
  | empty => rfl
  | schedule _ _ ok ih =>
    obtain ⟨pre, eq⟩ := absent_batch a absent (by simp [fund, transfer]) ok
    exact eq.trans (ih pre)
  | @update _ _ _ _ _ e _ _ _ _ _ ok ih =>
    obtain ⟨pre, eq⟩ := absent_batch a absent
      (by cases e <;> simp [movements, Flows.route, transfer]) ok
    exact eq.trans (ih pre)

/-- Positive dues imply both asset registration and sufficient funds, even
    if the initial ledger was inconsistent. No excess balance is needed. -/
theorem solvent (history : History v start book after) (a : Ledger.Asset)
    (positive : 0 < owed a book) :
    after.policy a ≠ .absent ∧ start.balance a v.custody + owed a book ≤ after.balance a v.custody := by
  have h := (custody history a).1
  refine ⟨?_, Nat.le_of_eq h.symm⟩
  intro absent
  rw [absent_history history a absent] at h
  omega

/-- The host grants the requested payments at their actual prefix
    states. This premise does not assume solvency or successful execution. -/
def Granted (auth : Ledger.Admit n) (l : Ledger.State n) : List (Ledger.Op n) → Prop
  | [] => True
  | op :: rest => auth l op = true ∧
    ∀ u, Ledger.step auth l op = some u → Granted auth u rest

private theorem payments {a : Ledger.Asset} {q : Nat}
    (history : History v start (left ++ (p,s) :: right) before)
    (positive : 0 < q) (bound : q ≤ due a (p,s))
    (grant : auth before ⟨a, .transfer v.custody p.owner q⟩ = true) :
    ∃ mid, Ledger.step auth before ⟨a, .transfer v.custody p.owner q⟩ = some mid := by
  have enough : q ≤ owed a (left ++ (p,s) :: right) := by
    simp only [owed, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega
  obtain ⟨registered, balance⟩ := solvent history a (Nat.lt_of_lt_of_le positive enough)
  have covers : q ≤ before.balance a v.custody := by omega
  simp [Ledger.step, Ledger.allowed, grant, registered, positive, covers]

private theorem singleton {op : Ledger.Op n} (h : Ledger.step auth before op = some after) :
    Ledger.run auth before [op] = some after := by simp [Ledger.run, h]

def refund (r : Row v) : List (Ledger.Op n) :=
  if r.2.status = .live then [⟨r.1.input, .transfer v.custody r.1.owner r.2.remaining⟩]
  else []

def claim (r : Row v) : List (Ledger.Op n) :=
  if r.2.claimed < r.2.executedOut then
    [⟨r.1.output, .transfer v.custody r.1.owner (r.2.executedOut - r.2.claimed)⟩]
  else []

def cancel (s : State) : State :=
  { s with remaining := 0, refunded := s.refunded + s.remaining,
           status := if s.status = .live then .cancelled else s.status }

def finish (r : Row v) : Row v :=
  (r.1, { cancel r.2 with claimed := r.2.executedOut })

def payouts (r : Row v) := refund r ++ claim r

private theorem reachable (history : History v start (left ++ (p,s) :: right) before) :
    Sound p.order s := by
  obtain ⟨_, _, _, schedule⟩ := p.admitted
  exact (accounting schedule (order_history history (p,s) (by simp))).1

private theorem cancel_one (history : History v start (left ++ (p,s) :: right) before)
    (grants : Granted auth before (refund (p,s) ++ ops)) :
    ∃ mid, History v start (left ++ (p, cancel s) :: right) mid ∧
      Granted auth mid ops ∧
      ∀ final, Ledger.run auth mid ops = some final →
        Ledger.run auth before (refund (p,s) ++ ops) = some final := by
  by_cases live : s.status = .live
  · simp only [refund, live, ite_true, List.cons_append, List.nil_append, Granted] at grants
    obtain ⟨mid, ok⟩ := payments history ((reachable history).active live).1
      (by simp [due]) grants.1
    have step : Step p.order s (.refund p.order.owner p.order.owner s.remaining false) (cancel s) := by
      simpa [cancel, live] using (Step.close (o := p.order) p.order.owner 1 false live
        (by decide) (by simp))
    refine ⟨mid, .update history step (singleton ok), grants.2 mid ok, ?_⟩
    intro final run
    simpa [refund, live, Ledger.run, ok] using run
  · have closed := (reachable history).closed live
    have same : cancel s = s := by
      cases s
      simp only at live closed
      simp [cancel, live, closed]
    exact ⟨before, by rwa [same], by simpa [refund, live] using grants,
      fun _ run => by simpa [refund, live] using run⟩

private theorem claim_one
    (history : History v start (left ++ (p,cancel s) :: right) before)
    (grants : Granted auth before (claim (p,s) ++ ops)) :
    ∃ mid, History v start (left ++ finish (p,s) :: right) mid ∧
      Granted auth mid ops ∧
      ∀ final, Ledger.run auth mid ops = some final →
        Ledger.run auth before (claim (p,s) ++ ops) = some final := by
  by_cases unpaid : s.claimed < s.executedOut
  · simp only [claim, unpaid, ite_true, List.cons_append, List.nil_append, Granted] at grants
    obtain ⟨mid, ok⟩ := payments history (Nat.sub_pos_of_lt unpaid)
      (by simp [due, cancel]) grants.1
    have closed : (cancel s).status ≠ .live := by simp [cancel]; split <;> simp_all
    have step : Step p.order (cancel s) (.claim p.order.owner (s.executedOut - s.claimed))
        (finish (p,s)).2 := .claim closed unpaid
    refine ⟨mid, .update history step (singleton ok), grants.2 mid ok, ?_⟩
    intro final run
    simpa [claim, unpaid, Ledger.run, ok] using run
  · have le : s.claimed ≤ s.executedOut := (reachable history).claims
    have same : finish (p,s) = (p,cancel s) := by
      simp [finish, cancel, Nat.le_antisymm le (Nat.le_of_not_gt unpaid)]
    exact ⟨before, by rwa [same], by simpa [claim, unpaid] using grants,
      fun _ run => by simpa [claim, unpaid] using run⟩

private theorem settle (history : History v start (left ++ (p,s) :: right) before)
    (grants : Granted auth before (payouts (p,s) ++ ops)) :
    ∃ mid, History v start (left ++ finish (p,s) :: right) mid ∧
      Granted auth mid ops ∧
      ∀ final, Ledger.run auth mid ops = some final →
        Ledger.run auth before (payouts (p,s) ++ ops) = some final := by
  simp only [payouts, List.append_assoc] at grants ⊢
  obtain ⟨_, cancelled, rest, first⟩ := cancel_one history grants
  obtain ⟨mid, paid, more, second⟩ := claim_one cancelled rest
  exact ⟨mid, paid, more, fun _ run => first _ (second _ run)⟩

/-- An owner may exit any row first, with no change to the other tickets.
    A live order needs cancellation first. Proceeds from any closed status,
    including stale removal, remain collectible. -/
theorem exit_one (history : History v start (left ++ (p,s) :: right) before)
    (grants : Granted auth before (payouts (p,s))) :
    ∃ mid, History v start (left ++ finish (p,s) :: right) mid ∧
      Ledger.run auth before (payouts (p,s)) = some mid := by
  obtain ⟨mid, paid, _, run⟩ := settle (ops := []) history (by simpa using grants)
  exact ⟨mid, paid, by simpa using run mid rfl⟩

/-- Every exit pays only the ticket owner. At every other account besides
    custody the balance is unchanged, even if the caller of a prior stale
    removal and the owner are different. -/
theorem payout_effects (history : History v start (left ++ (p,s) :: right) before)
    (ok : Ledger.run auth before (payouts (p,s)) = some after) (a : Ledger.Asset) (i : Fin n) :
    after.balance a i + (if i = v.custody then due a (p,s) else 0) =
      before.balance a i + (if i = p.owner then due a (p,s) else 0) := by
  have bal := (Accounting.exact_batch a i ok).1
  have empty := (reachable history).closed
  have paid : ¬s.claimed < s.executedOut → s.executedOut - s.claimed = 0 := by omega
  by_cases live : s.status = .live <;> by_cases unpaid : s.claimed < s.executedOut
  all_goals
    simp [payouts, refund, claim, live, unpaid, Accounting.sumFor, Ledger.debit, Ledger.credit] at bal
    simp only [due]
    by_cases hook : i = v.custody <;> by_cases owner : i = p.owner <;>
      simp [hook, owner] at bal ⊢ <;> grind

private theorem settle_tail (history : History v start (left ++ right) before)
    (grants : Granted auth before (right.flatMap payouts)) :
    ∃ final, History v start (left ++ right.map finish) final ∧
      Ledger.run auth before (right.flatMap payouts) = some final := by
  induction right generalizing left before with
  | nil => exact ⟨before, history, rfl⟩
  | cons r right ih =>
    rcases r with ⟨p,s⟩
    rw [List.flatMap_cons] at grants ⊢
    obtain ⟨mid, paid, more, run⟩ := settle history grants
    obtain ⟨final, all, done⟩ := ih (left := left ++ [finish (p,s)])
      (before := mid) (by simpa using paid) more
    exact ⟨final, by simpa using all, run _ done⟩

private theorem grants_required (ok : Ledger.run auth before ops = some after) :
    Granted auth before ops := by
  induction ops generalizing before with
  | nil => trivial
  | cons op tail ih =>
    cases h : Ledger.step auth before op with
    | none => simp [Ledger.run, h] at ok
    | some mid =>
      refine ⟨(Ledger.exact_step h).1, ?_⟩
      intro u eq
      rw [h] at eq
      cases eq
      exact ih (by simpa [Ledger.run, h] using ok)

/-- A completed exit cannot be replayed as any order operation, and its
    payout list is empty. Existing terminal statuses are preserved. -/
theorem terminal (r : Row v) :
    ((r.2.status ≠ .live) → (finish r).2.status = r.2.status) ∧
    payouts (finish r) = [] ∧
    ∀ e t, ¬ Step r.1.order (finish r).2 e t := by
  have closed : (finish r).2.status ≠ .live := by simp [finish, cancel]; split <;> simp_all
  have full : (finish r).2.claimed = (finish r).2.executedOut := rfl
  refine ⟨fun h => by simp [finish, cancel, h], by simp [payouts, refund, claim, closed, full], ?_⟩
  intro e t step
  cases step <;> grind

private theorem no_dues (book : Book v) (a : Ledger.Asset) :
    owed a (book.map finish) = 0 := by
  induction book with
  | nil => rfl
  | cons r _ ih =>
    have zero : due a (finish r) = 0 := by
      unfold due finish
      split <;> split <;> simp [cancel]
    simp only [owed, List.map_cons, List.sum_cons, zero, Nat.zero_add] at ih ⊢
    exact ih

/-- The owner exits change no executed quantities. The equations refer
    directly to the pre-exit book, without subtracting or counting already
    refunded inputs and already claimed proceeds twice. -/
structure Settled (start : Ledger.State n) (book : Book v) (final : Ledger.State n) : Prop where
  history : History v start (book.map finish) final
  restored : ∀ a, final.balance a v.custody = start.balance a v.custody ∧
    final.supply a = start.supply a
  owners : ∀ a i, i ≠ v.custody → i ≠ v.vault →
    final.balance a i + (book.map fun r =>
      if r.1.owner = i ∧ r.1.input = a then r.2.executedIn else 0).sum =
    start.balance a i + (book.map fun r =>
      if r.1.owner = i ∧ r.1.output = a then r.2.executedOut else 0).sum

/-- After any successful history, all remaining inputs and proceeds can be
    returned in book order if and only if the host grants those transfers.
    The proof constructs owner cancellations and claims without assuming
    that a transfer succeeds, a pool trades or a tick arrives. -/
theorem exit_all (history : History v start book before) :
    Granted auth before (book.flatMap payouts) ↔
      ∃ final, Ledger.run auth before (book.flatMap payouts) = some final ∧
        Settled start book final := by
  constructor
  · intro grants
    obtain ⟨final, paid, ok⟩ := settle_tail (left := []) (right := book)
      (start := start) (by simpa using history) grants
    rw [List.nil_append] at paid
    refine ⟨final, ok, paid, fun a => ?_, fun a i outside external => ?_⟩
    · simpa [no_dues] using custody paid a
    · simpa [List.map_map] using! user_balance paid a i outside external
  · rintro ⟨_, ok, _⟩
    exact grants_required ok

/-- A native tick trades strictly between the pool and custody. It cannot
    change another account's net balance, including the router if distinct. -/
theorem tick_balance {b : TwammTick.Projection.Book} {now : Nat}
    {xs : List TwammTick.Projection.Pick} {next : Book v}
    (steps : TwammTick.Execute b now v xs book before next after)
    (a : Ledger.Asset) (i : Fin n) (outside : i ≠ v.custody) (external : i ≠ v.vault) :
    after.balance a i = before.balance a i := by
  induction steps with
  | done => rfl
  | next _ _ _ out admitted _ ih =>
    rw [ih]
    have bal := (Accounting.exact_batch a i admitted).1
    cases out <;> simp [movements, Flows.route, Accounting.sumFor, Ledger.debit, Ledger.credit,
      outside, external] at bal <;> omega

/-- A successful native batch preserves the ability to exit without further
    swaps. The owner payouts use the amounts recorded after the batch. -/
theorem exit_after_tick {b : TwammTick.Projection.Book} {now : Nat} {next : Book v}
    (snap : TwammTick.Snapshot b) (prior : History v start book before)
    (steps : TwammTick.Execute b now v (TwammTick.Projection.batch b now) book before next after) :
    Granted auth after (next.flatMap payouts) ↔
      ∃ final, Ledger.run auth after (next.flatMap payouts) = some final ∧
        Settled start next final :=
  exit_all (TwammTick.history snap (fun _ h => h) prior steps)

end SoraSwap.TwammHistory
