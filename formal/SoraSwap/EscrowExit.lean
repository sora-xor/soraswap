/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowExecution

/-!
Owner cancellation in ConditionalEscrow and IntentSettlementRouter, and
strictly expired refunds in ConditionalEscrow. The histories and calls are
those of the checked EscrowExecution projection, with its assumptions on
complete records, authenticated contexts, separate custody and atomicity.
-/
namespace SoraSwap.EscrowExit
open Escrow EscrowExecution EscrowExecution.Projection

variable {n : Nat} {v : Venue} {c : Config n} {ctx : Context n}
  {s t : State n} {id j opened : Nat} {o : Offer n} {l u : L n}
  {auth : Ledger.Admit n} {call : Call n} {out : Result n}
  {receipt : Option (Receipt n)}

private theorem move_policy {coin : Ledger.Asset} {x y : Fin n} {q : Nat}
    (paid : Move auth l coin x y q u) : u.policy = l.policy := by
  unfold Move at paid
  split at paid
  · rw [paid]
  · funext a
    by_cases same : a = coin
    · subst a
      exact Ledger.transfer_policy paid.2
    · exact (Ledger.frame paid.2 a same).1

private theorem policy (step : Step c auth s j receipt t) : t.ledger.policy = s.ledger.policy := by
  cases step with
  | fund _ _ _ _ _ paid => exact move_policy paid
  | finish _ _ _ _ _ done =>
    cases done with
    | fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ delivery net fee =>
      exact (move_policy fee).trans ((move_policy net).trans (move_policy delivery))
    | _ => rename_i paid; exact move_policy paid

/-- Any open row either survived untouched or was just funded with a
    positive transfer, which required the asset to be registered. -/
private theorem origin (step : Step c auth s j receipt t)
    (found : t.book id = some ⟨o,opened,none⟩) :
    s.book id = some ⟨o,opened,none⟩ ∨
      (id = j ∧ receipt = none ∧ s.ledger.policy o.asset ≠ .absent) := by
  by_cases same : id = j
  · subst j
    cases step with
    | fund _ _ _ _ valid paid =>
      simp [write] at found
      obtain ⟨rfl,rfl⟩ := found
      simp only [Move, ite_eq_right (Nat.ne_of_gt valid.1)] at paid
      refine .inr ⟨rfl,rfl,?_⟩
      intro absent
      simp [Ledger.step, Ledger.allowed, absent] at paid
    | finish => simp [write] at found
  · left
    cases step <;> simpa [write, same] using found

private theorem recorded {p : Offer n} (ok : fund c ctx s id p = some out)
    (found : out.state.book id = some ⟨o,opened,none⟩) : o = p := by
  unfold fund at ok
  split at ok
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp ok
    simp [write] at found
    exact found.1.symm
  · contradiction

private theorem new_venue (ok : execute v c ctx s id call = some out)
    (fresh : out.receipt = none) (found : out.state.book id = some ⟨o,opened,none⟩) :
    venue o.kind = v := by
  have done := (admitted ok).2.2
  cases call with
  | openEscrow | openIntent =>
    rw [perform] at done
    split at done
    · rename_i guard
      rw [recorded done found]
      exact guard.1.symm
    · contradiction
  | _ =>
    obtain ⟨_, _, _, closed⟩ := resolved (by trivial) ok
    simp [fresh] at closed

theorem registration (calls : History v c (initial l) s)
    (found : s.book id = some ⟨o,opened,none⟩) :
    s.ledger.policy o.asset ≠ .absent ∧ venue o.kind = v ∧
      (v = .escrow ∨ c.custody ≠ c.fees) := by
  induction calls with
  | start => contradiction
  | @next t _ ctx j call ih =>
    unfold applyCall at found ⊢
    cases ok : execute v c ctx t j call with
    | none =>
      simp [ok] at found
      exact ih found
    | some out =>
      simp [ok] at found
      have step := refinement ok
      simp only [Option.map_some, Option.getD_some, policy step]
      rcases origin step found with earlier | ⟨rfl, fresh, registered⟩
      · exact ih earlier
      · exact ⟨registered, new_venue ok fresh found, (admitted ok).2.1⟩

def payment (c : Config n) (o : Offer n) : Ledger.Op n :=
  ⟨o.asset, .transfer c.custody o.owner o.amount⟩

/-- A singleton cut of the reserve bound covers the exact payment. Neither
    expiry nor the solver fee changes the amount the maker can recover. -/
theorem available (base : Ledger.Backed l) (calls : History v c (initial l) s)
    (found : s.book id = some ⟨o,opened,none⟩) :
    c.custody ≠ o.owner ∧ 0 < o.amount ∧
      Ledger.allowed s.ledger o.asset (payment c o).action = true := by
  obtain ⟨safe, _, covered, separate⟩ := accounting base calls
  have pos : 0 < o.amount := (safe.2 id _ found).1
  have enough := covered o.asset [id] (by simp)
  simp [reserved, found, due, units] at enough
  have present := (registration calls found).1
  exact ⟨Ne.symm (separate id _ found), pos, by simp [Ledger.allowed, payment, present, pos, enough]⟩

private theorem granted (base : Ledger.Backed l) (calls : History v c (initial l) s)
    (found : s.book id = some ⟨o,opened,none⟩) :
    (∃ u, move auth s.ledger o.asset c.custody o.owner o.amount = some u) ↔
      auth s.ledger (payment c o) = true := by
  obtain ⟨distinct, pos, legal⟩ := available base calls found
  unfold payment at legal ⊢
  simp only [move, pos, ite_true, Ledger.step, legal, Bool.and_true]
  split <;> simp_all

private theorem cancel_at (calls : History v c (initial l) s)
    (found : s.book id = some ⟨o,opened,none⟩) :
    execute v c ctx s id .cancel =
      if ctx.assetOps ∧ o.owner = ctx.actor then
        (move ctx.auth s.ledger o.asset c.custody o.owner o.amount).map
          (finish ctx s id ⟨o,opened,none⟩ .cancelled)
      else none := by
  obtain ⟨_, route, bound⟩ := registration calls found
  by_cases owner : o.owner = ctx.actor <;>
    simp [execute, perform, found, status, resolve, route, bound, owner]

private theorem refund_at (calls : History .escrow c (initial l) s)
    (found : s.book id = some ⟨o,opened,none⟩) :
    execute .escrow c ctx s id .refund =
      if ctx.assetOps ∧ 0 < o.expiry ∧ o.expiry < ctx.slot then
        (move ctx.auth s.ledger o.asset c.custody o.owner o.amount).map
          (finish ctx s id ⟨o,opened,none⟩ .refunded)
      else none := by
  have route := (registration calls found).2.1
  cases terms : o.kind <;>
    simp [execute, perform, found, status, resolve, venue, terms] at route ⊢
  cases ctx.assetOps <;> simp

/-- In either venue the owner can withdraw the full input while open,
    including before or after expiry and for an offer without an expiry. -/
theorem cancel_iff (base : Ledger.Backed l) (calls : History v c (initial l) s) :
    (∃ out, execute v c ctx s id .cancel = some out) ↔
      ctx.assetOps ∧ ∃ o opened, s.book id = some ⟨o,opened,none⟩ ∧ o.owner = ctx.actor ∧
        ctx.auth s.ledger (payment c o) = true := by
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨⟨o,opened,_⟩,found,_,empty,_⟩ := selected (by trivial) ok
    cases empty
    rw [cancel_at calls found] at ok
    split at ok
    · rename_i guard
      obtain ⟨u,paid,_⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨guard.1, o, opened, found, guard.2, (granted base calls found).mp ⟨u,paid⟩⟩
    · contradiction
  · rintro ⟨ops,o,opened,found,owner,grant⟩
    obtain ⟨u,paid⟩ := (granted base calls found).mpr grant
    simp [cancel_at calls found, ops, ← owner, paid]

/-- Any AssetOps caller can trigger the refund only after a nonzero
    expiry. The required grant always pays the original owner. -/
theorem refund_iff (base : Ledger.Backed l) (calls : History .escrow c (initial l) s) :
    (∃ out, execute .escrow c ctx s id .refund = some out) ↔
      ctx.assetOps ∧ ∃ o opened, s.book id = some ⟨o,opened,none⟩ ∧
        0 < o.expiry ∧ o.expiry < ctx.slot ∧ ctx.auth s.ledger (payment c o) = true := by
  constructor
  · rintro ⟨out,ok⟩
    obtain ⟨⟨o,opened,_⟩,found,_,empty,_⟩ := selected (by trivial) ok
    cases empty
    rw [refund_at calls found] at ok
    split at ok
    · rename_i guard
      obtain ⟨u,paid,_⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨guard.1, o, opened, found, guard.2.1, guard.2.2, (granted base calls found).mp ⟨u,paid⟩⟩
    · contradiction
  · rintro ⟨ops,o,opened,found,positive,expired,grant⟩
    obtain ⟨u,paid⟩ := (granted base calls found).mpr grant
    simp [refund_at calls found, ops, positive, expired, paid]

private theorem late_payment {r : Receipt n} (route : venue o.kind = v)
    (finite : 0 < o.expiry ∨ v = .router) (past : o.expiry < r.slot)
    (paid : Resolve c auth o l r u) :
    ((r.outcome = .cancelled ∧ r.caller = o.owner) ∨ (r.outcome = .refunded ∧ v = .escrow)) ∧
    Move auth l o.asset c.custody o.owner o.amount u := by
  cases paid with
  | accept _ _ _ _ _ _ terms _ live _ =>
    simp [terms, venue] at route
    subst v
    simp at finite past
    omega
  | fill _ _ _ _ _ _ _ _ _ _ _ _ _ live =>
    simp at past
    omega
  | cancel _ _ moved => exact ⟨.inl ⟨rfl,rfl⟩, moved⟩
  | refund _ _ _ _ _ terms _ moved =>
    simp [terms, venue] at route
    exact ⟨.inr ⟨rfl,route.symm⟩, moved⟩

/-- After a finite deadline, even a matching acceptance trigger or an
    otherwise valid solver fill cannot redirect the principal. An escrow
    expiry of zero means no deadline. An intent deadline of zero is finite. -/
theorem expired (found : s.book id = some ⟨o,opened,none⟩)
    (finite : 0 < o.expiry ∨ v = .router) (past : o.expiry < ctx.slot)
    (ok : execute v c ctx s id call = some out) :
    ((call = .cancel ∧ ctx.actor = o.owner ∧ out.receipt = some ⟨ctx.actor,ctx.slot,.cancelled⟩) ∨
      (call = .refund ∧ v = .escrow ∧ out.receipt = some ⟨ctx.actor,ctx.slot,.refunded⟩)) ∧
    Move ctx.auth s.ledger o.asset c.custody o.owner o.amount out.state.ledger := by
  have close : closing call := by
    have h := (admitted ok).2.2
    cases call <;> first | trivial | simp [perform, fund, found] at h
  obtain ⟨row,seen,route,_,done⟩ := selected close ok
  cases Option.some.inj (found.symm.trans seen)
  obtain ⟨outcome, ledger, binding, paid, rfl⟩ := completion done
  obtain ⟨action, moved⟩ := late_payment route finite past paid
  refine ⟨?_, moved⟩
  change (outcome = .cancelled ∧ ctx.actor = o.owner) ∨ (outcome = .refunded ∧ v = .escrow) at action
  rcases action with ⟨rfl,owner⟩ | ⟨rfl,venueEq⟩
  ·
    have action : call = .cancel := by cases call <;> simp [Binding] at binding ⊢
    exact .inl ⟨action,owner,rfl⟩
  ·
    have action : call = .refund := by cases call <;> simp [Binding] at binding ⊢
    exact .inr ⟨action,venueEq,rfl⟩

/-- If both exits are admitted from the same open escrow, they produce
    the same final ledger even with different callers, slots and grants.
    The winning receipt distinguishes the two paths. Either winner excludes
    the competing call. Later attempts are covered by EscrowExecution.no_replay. -/
theorem race {maker keeper : Context n} (base : Ledger.Backed l)
    (calls : History .escrow c (initial l) s) (found : s.book id = some ⟨o,opened,none⟩)
    (makerOps : maker.assetOps) (owner : o.owner = maker.actor)
    (keeperOps : keeper.assetOps) (positive : 0 < o.expiry) (past : o.expiry < keeper.slot)
    (cancelGrant : maker.auth s.ledger (payment c o))
    (refundGrant : keeper.auth s.ledger (payment c o)) :
    ∃ ledger,
      let cancelled := finish maker s id ⟨o,opened,none⟩ .cancelled ledger
      let refunded := finish keeper s id ⟨o,opened,none⟩ .refunded ledger
      execute .escrow c maker s id .cancel = some cancelled ∧
      execute .escrow c keeper s id .refund = some refunded ∧
      execute .escrow c keeper cancelled.state id .refund = none ∧
      execute .escrow c maker refunded.state id .cancel = none ∧
      ledger.balance o.asset o.owner = s.ledger.balance o.asset o.owner + o.amount ∧
      ledger.balance o.asset c.custody + o.amount = s.ledger.balance o.asset c.custody ∧
      ledger.supply = s.ledger.supply := by
  obtain ⟨ledger, paid⟩ := (granted base calls found).mpr cancelGrant
  have same : move keeper.auth s.ledger o.asset c.custody o.owner o.amount = some ledger := by
    unfold payment at cancelGrant refundGrant
    simpa [move, Ledger.step, cancelGrant, refundGrant] using paid
  have cancel : execute .escrow c maker s id .cancel =
      some (finish maker s id ⟨o,opened,none⟩ .cancelled ledger) := by
    simp [cancel_at calls found, makerOps, ← owner, paid]
  have refund : execute .escrow c keeper s id .refund =
      some (finish keeper s id ⟨o,opened,none⟩ .refunded ledger) := by
    simp [refund_at calls found, keeperOps, positive, past, same]
  have distinct := (available base calls found).1
  obtain ⟨balances, _, supply, _⟩ := transfer_exact (move_iff.mp paid)
  exact ⟨ledger, cancel, refund, no_replay (by trivial) cancel .start _ _,
    no_replay (by trivial) refund .start _ _, by simpa [distinct.symm] using balances o.owner,
    by simpa [distinct] using balances c.custody, supply⟩

end SoraSwap.EscrowExit
