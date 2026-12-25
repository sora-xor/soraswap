/- SPDX-License-Identifier: Apache-2.0 -/
import Lean
import Iroha.Isi.Governance.SccpReach
import SoraSwap.BridgeReconciliation

/-!
Positive local payouts in two settlement systems. Each receipt comes
from a successful transition in its own model and records the asset paid.
Native amounts include fee credits and use SCCP's conversion to ledger
units. A vault self-release, a bounce, a hold or a zero claim is not a
positive payment here.

Each SCCP route pays the asset of its own network, which need not be XOR.
A release in another asset still counts as a settlement of its burn, but
amounts are added or compared only in one asset. Results about XOR totals
take the equality of the route's asset and XOR as a premise.

The histories project the replay records, not a common world state. The
caller must identify a canonical burn by its native id, translate that id
consistently to a contract message name, and map the local asset to the
native XOR definition, `Binding.coin`.
History.single uses a fixed payer per id. Guarded.single instead requires
an atomic check at each payment. The public-handler result tests whether
two successful inbounds for one id pass the receipt audit. It does not
establish the existence or enforcement of a governed adapter.
-/

namespace SoraSwap.NativeSettlement
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp

variable {P : Type} {n : Nat}

inductive Payer where
  | route | vault
  deriving DecidableEq, Repr

structure Receipt where
  id : Nat
  payer : Payer
  asset : AssetDefId
  amount : Nat
  deriving DecidableEq, Repr

def Receipt.key (r : Receipt) := (r.id, r.payer)

/-- The amount paid in one asset. Receipts in other assets do not count. -/
def total (coin : AssetDefId) (rows : List Receipt) : Nat :=
  ((rows.filter fun r => decide (r.asset = coin)).map Receipt.amount).sum

/-- `xor` is the contract's local index and `coin` the native definition
    that it stands for. Nothing in either model checks this mapping. -/
structure Binding (n : Nat) where
  bridge : Settlement.Registry n
  name : Nat → Nat
  xor : Nat
  coin : AssetDefId

structure Snapshot (P : Type) (n : Nat) where
  route : State P
  vault : Settlement.State n

def Closed (c : Binding n) (s : Snapshot P n) (key : Nat × Payer) : Prop :=
  match key.2 with
  | .route => ∃ m, s.route.inbound key.1 = some m ∧ m.status.isPending = false
  | .vault => s.vault.consumed (c.name key.1) = true

/-- Holds, failures and other intervening events can be omitted from
    the payment list only if they preserve the replay evidence. -/
def Keeps (s t : Snapshot P n) : Prop :=
  Kept s.route t.route ∧ ∀ j, s.vault.consumed j → t.vault.consumed j

variable {c : Binding n} {s t u : Snapshot P n} {r : Receipt} {rs : List Receipt}

theorem Keeps.closed (history : Keeps s t) {key} (done : Closed c s key) :
    Closed c t key := by
  rcases key with ⟨i, side⟩
  cases side with
  | vault => exact history.2 _ done
  | route =>
    obtain ⟨m, seen, terminal⟩ := done
    exact ⟨m, history.1.inbound i m seen terminal, terminal⟩

/-- The local callee must pay a different recipient in its home asset.
    Native credits count once as a group, including any separate fee leg.
    A native release counts in whichever asset its route pays. -/
inductive Payment (c : Binding n) : Snapshot P n → Receipt → Snapshot P n → Prop where
  | route {e : Env P} {w v : World (State P)} {i b created q cs m} {bridge}
      (row : w.fam.inbound i = some m)
      (run : (settleInbound e i).run w = .ok (b, v))
      (pay : decideInbound e w.fam w.ledger i = .release created q cs)
      (positive : 0 < q) :
      Payment c ⟨w.fam, bridge⟩ ⟨i, .route, e.asset m.network, q * Sccp.unit⟩ ⟨v.fam, bridge⟩
  | vault {p auth a b e caller recipient i} {route : State P}
      (run : Settlement.settle c.bridge p auth a e = some b)
      (incoming : e.direction = .receive caller recipient)
      (identity : e.id = c.name i)
      (home : c.bridge.homeDomain (c.bridge.key e.route) = 0)
      (asset : c.bridge.asset (c.bridge.key e.route) = c.xor)
      (distinct : recipient ≠ c.bridge.vault (c.bridge.key e.route)) :
      Payment c ⟨route, a⟩ ⟨i, .vault, c.coin, e.amount⟩ ⟨route, b⟩

theorem Payment.once (step : Payment c s r t) :
    Keeps s t ∧ ¬Closed c s r.key ∧ Closed c t r.key ∧ 0 < r.amount := by
  cases step with
  | route _ run pay positive =>
    have done := (settleInbound_ok ..).mp run
    obtain ⟨m, st, seen, pending, installed, held⟩ := settled_record done
    refine ⟨⟨kept_settled done, fun _ h => h⟩, ?_, ?_, Nat.mul_pos positive (by decide)⟩
    · rintro ⟨earlier, same, terminal⟩
      have eq := Option.some.inj (same.symm.trans seen)
      rw [eq, pending] at terminal
      contradiction
    · refine ⟨{ m with status := st }, ?_, ?_⟩
      · dsimp [Receipt.key]
        rw [installed, put_same]
      · change st.isPending = false
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨_, _, hold⟩ := held.mp h
        rw [pay] at hold
        contradiction
  | vault run incoming identity home asset distinct =>
    obtain ⟨_, before, after, _⟩ := Settlement.incoming_guard run incoming
    rw [identity] at before after
    refine ⟨⟨Kept.refl _, ?_⟩, ?_, after, (Settlement.route_guard run).2.2.2⟩
    · intro j
      exact (Settlement.monotone (.cons run (.nil _)) j 0).1
    · exact fun used => Bool.false_ne_true (before.symm.trans used)

private theorem credits_total (a : AccountId) (q fee : Nat) (sink : Option AccountId)
    (ok : fee ≠ 0 → sink ≠ none) (bounded : fee ≤ q) :
    ((credits a (q - fee) sink fee).map Prod.snd).sum = q := by
  unfold credits
  cases sink <;> simp only
  all_goals repeat' split
  all_goals simp_all <;> omega

/-- The gross payout uses the current revision liability and the remaining
    release quota at decision time, after any staging or reconciliation. -/
def WithinLimit (s : State P) (i : Nat) (m : InRec) (q : Nat) : Prop :=
  ∃ x unlock, rev s m.network m.revision = some x ∧ s.unlock i = some unlock ∧
    q ≤ x.liability ∧ s.released (m.network, m.revision) + q ≤
      (if unlock ≤ s.clock then x.cap else x.cap / 10)

private theorem release_shape {e : Env P} {s : State P} {l : Iroha.Ledger} {i m created q cs}
    (seen : s.inbound i = some m)
    (pay : decideInbound e s l i = .release created q cs) :
    let fee := min m.fee q
    let sink := if fee = 0 then none else s.feeSink
    WithinLimit s i m q ∧ ∃ a reg, e.classify s.pol l m.recipient = some (.creditable a reg) ∧
      (fee ≠ 0 → sink ≠ none) ∧ created = (if 0 < q - fee ∧ reg = false then some a else none) ∧
      cs = credits a (q - fee) sink fee := by
  simp only [decideInbound, seen] at pay
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  rename_i x _ revision
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  split at pay <;> try contradiction
  rename_i funded
  split at pay <;> try contradiction
  rename_i allowed
  split at pay <;> try contradiction
  · rename_i a reg classified
    unfold decideRelease at pay
    dsimp only at pay
    split at pay <;> try contradiction
    rename_i permitted
    split at pay <;> try contradiction
    split at pay <;> try contradiction
    cases pay
    refine ⟨?_, a, reg, classified, ?_, rfl, rfl⟩
    · cases atClock : s.unlock i with
      | none => simp [releaseAllowed, atClock] at allowed
      | some unlock =>
        refine ⟨x, unlock, revision, atClock, Nat.le_of_not_gt funded, ?_⟩
        simpa [releaseAllowed, atClock] using allowed
    intro positive
    rw [if_neg positive]
    exact fun absent => permitted ⟨positive, absent⟩
  · unfold decideBounce at pay
    dsimp only at pay
    repeat' first | contradiction | split at pay

theorem release_total {e : Env P} {s : State P} {l : Iroha.Ledger} {i created q cs}
    (pay : decideInbound e s l i = .release created q cs) : (cs.map Prod.snd).sum = q := by
  cases seen : s.inbound i with
  | none => simp [decideInbound, seen] at pay
  | some m =>
    obtain ⟨_, a, _, _, present, _, rfl⟩ := release_shape seen pay
    exact credits_total a _ _ _ present (Nat.min_le_right ..)

private theorem claim_pol (s : State P) (n r face : Nat) :
    (claim s n r face).pol = s.pol := by
  unfold claim
  split
  · split <;> rfl
  · rfl

private theorem debit_pol (s : State P) (n r q : Nat) :
    (debit s n r q).pol = s.pol := by
  unfold debit setRev
  split
  · rfl
  · split <;> rfl

/-- The decision is not evidence of payment on its own. Recover the
    actual credits out of the registered route escrow from a successful run.
    Every credit moves the asset of the inbound record's network.
    PaidAll includes the kernel's charge plans and every admitted movement. -/
theorem route_credits {e : Env P} {w v : World (State P)} {i b created q cs}
    (run : (settleInbound e i).run w = .ok (b, v))
    (pay : decideInbound e w.fam w.ledger i = .release created q cs) :
    (cs.map Prod.snd).sum = q ∧ ∃ m t,
      w.fam.inbound i = some m ∧ w.fam.routes.get m.network = some t ∧
      PaidAll e w.authz m.network t.escrow cs w.fam.pol
        (withAccounts w.ledger (newAccount (.release created q cs))) v.fam.pol v.ledger := by
  refine ⟨release_total pay, ?_⟩
  obtain ⟨m, hm, _, ⟨p, l, paid, rfl⟩, _⟩ := (settleInbound_ok ..).mp run
  rw [pay] at paid ⊢
  cases route : w.fam.routes.get m.network with
  | none =>
    simp [decideInbound, hm, route] at pay
    split at pay <;> contradiction
  | some t =>
    refine ⟨m, t, hm, route, ?_⟩
    simpa [payouts, route, inboundAfter, claim_pol, setIn, decPending, debit_pol] using paid

theorem vault_credits {p auth a b e caller recipient}
    (run : Settlement.settle c.bridge p auth a e = some b)
    (incoming : e.direction = .receive caller recipient)
    (home : c.bridge.homeDomain (c.bridge.key e.route) = 0)
    (asset : c.bridge.asset (c.bridge.key e.route) = c.xor)
    (distinct : recipient ≠ c.bridge.vault (c.bridge.key e.route)) :
    let vault := c.bridge.vault (c.bridge.key e.route)
    b.ledger.balance c.xor vault + e.amount = a.ledger.balance c.xor vault ∧
    b.ledger.balance c.xor recipient = a.ledger.balance c.xor recipient + e.amount ∧
    b.ledger.supply c.xor = a.ledger.supply c.xor := by
  simpa [home, asset, distinct] using Settlement.inbound_exact run incoming

inductive History (c : Binding n) : Snapshot P n → List Receipt → Snapshot P n → Prop where
  | nil (s : Snapshot P n) : History c s [] s
  | other {s t u : Snapshot P n} {rs : List Receipt} : Keeps s t → History c t rs u → History c s rs u
  | pay {s t u : Snapshot P n} {r : Receipt} {rs : List Receipt} : Payment c s r t → History c t rs u → History c s (r :: rs) u

theorem History.excludes (run : History c s rs t) {key} (done : Closed c s key) :
    key ∉ rs.map Receipt.key := by
  induction run with
  | nil => simp
  | other keep _ ih => exact ih (keep.closed done)
  | pay step _ ih =>
    obtain ⟨keep, fresh, _⟩ := step.once
    simp only [List.map_cons, List.mem_cons]
    rintro (eq | later)
    · subst key
      exact fresh done
    · exact ih (keep.closed done) later

/-- Replaying a positive payment at the same payer is impossible even
    if the other payer or intervening calls update their own records. -/
theorem History.separate (run : History c s rs t) : (rs.map Receipt.key).Nodup := by
  induction run with
  | nil => simp
  | other _ _ ih => exact ih
  | pay step tail ih => exact List.nodup_cons.mpr ⟨tail.excludes step.once.2.2.1, ih⟩

/-- A finite audit on receipts alone. Compare the payer, not the amount.
    A smaller second payment would still be a second settlement. -/
def audit (rows : List Receipt) : Bool :=
  rows.all fun x => rows.all fun y => x.id != y.id || x.payer == y.payer

theorem audit_iff :
    audit rs = true ↔ ∀ x ∈ rs, ∀ y ∈ rs, x.id = y.id → x.payer = y.payer := by
  simp [audit, List.all_eq_true]
  constructor
  · exact fun h x hx y hy eq => (h x hx y hy).resolve_left (fun ne => ne eq)
  · intro h x hx y hy
    by_cases same : x.id = y.id
    · exact .inr (h x hx y hy same)
    · exact .inl same

private theorem only (ok : (rs.map Receipt.id).Nodup) (member : r ∈ rs) :
    rs.filter (fun x => x.id == r.id) = [r] := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨new, rest⟩ := List.nodup_cons.mp ok
    rcases List.mem_cons.mp member with eq | later
    · subst x
      have absent : xs.filter (fun x => x.id == r.id) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy same
        exact new (List.mem_map.mpr ⟨y, hy, beq_iff_eq.mp same⟩)
      simp [absent]
    · have diff : x.id ≠ r.id := fun eq => new (List.mem_map.mpr ⟨r, later, eq.symm⟩)
      simp [diff, ih rest later]

theorem History.unique_iff (run : History c s rs t) :
    (rs.map Receipt.id).Nodup ↔ audit rs = true := by
  constructor
  · intro ok
    apply audit_iff.mpr
    intro a ha b hb eq
    have member : b ∈ rs.filter (fun x => x.id == a.id) :=
      List.mem_filter.mpr ⟨hb, beq_iff_eq.mpr eq.symm⟩
    rw [only ok ha] at member
    exact congrArg Receipt.payer (List.eq_of_mem_singleton member).symm
  · intro agree
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp run.separate).imp_of_mem
    intro a b ha hb diff eq
    exact diff (Prod.ext eq (audit_iff.mp agree a ha b hb eq))

/-- Governance must fix and enforce the same payer function everywhere.
    The conclusion is conditional on a payment and implies no delivery bound. -/
theorem History.single (run : History c s rs t) (payer : Nat → Payer)
    (assigned : ∀ x ∈ rs, x.payer = payer x.id) (member : r ∈ rs) :
    let paid := rs.filter (fun x => x.id == r.id)
    paid = [r] ∧ (paid.map Receipt.amount).sum = r.amount := by
  have matchId : audit rs = true := audit_iff.mpr (fun a ha b hb same => by
    rw [assigned a ha, assigned b hb, same])
  have eq := only (run.unique_iff.mpr matchId) member
  simp [eq]

theorem two_payers (i amount other : Nat) (paid coin : AssetDefId) :
    let rows : List Receipt := [⟨i, .route, paid, amount⟩, ⟨i, .vault, coin, other⟩]
    (rows.map Receipt.key).Nodup ∧ audit rows = false := by
  simp [Receipt.key, audit]

/-- Two independent successes with the same canonical id can be
    composed in the projection. No shared hosting state is inferred. The
    audit fails for any route asset. Only a route that pays XOR also
    makes the XOR total exceed each payment. -/
theorem independent {e : Env P} {w v : World (State P)} {i done created q cs m}
    {p auth a b msg caller recipient}
    (row : w.fam.inbound i = some m)
    (native : (settleInbound e i).run w = .ok (done, v))
    (release : decideInbound e w.fam w.ledger i = .release created q cs)
    (positive : 0 < q)
    (localRun : Settlement.settle c.bridge p auth a msg = some b)
    (incoming : msg.direction = .receive caller recipient)
    (identity : msg.id = c.name i)
    (home : c.bridge.homeDomain (c.bridge.key msg.route) = 0)
    (asset : c.bridge.asset (c.bridge.key msg.route) = c.xor)
    (distinct : recipient ≠ c.bridge.vault (c.bridge.key msg.route)) :
    let rows : List Receipt :=
      [⟨i, .route, e.asset m.network, q * Sccp.unit⟩, ⟨i, .vault, c.coin, msg.amount⟩]
    History c ⟨w.fam, a⟩ rows ⟨v.fam, b⟩ ∧ audit rows = false ∧
      (e.asset m.network = c.coin →
        q * Sccp.unit < total c.coin rows ∧ msg.amount < total c.coin rows) := by
  refine ⟨.pay (.route row native release positive)
    (.pay (.vault localRun incoming identity home asset distinct) (.nil _)),
    (two_payers ..).2, fun same => ?_⟩
  have localPos := (Settlement.route_guard localRun).2.2.2
  have nativePos := Nat.mul_pos positive (show 0 < Sccp.unit by decide)
  simp only [total, same, decide_true, List.filter_cons_of_pos, List.filter_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

/-- A second possible governance rule checks the other payer's replay
    record atomically on *each* payment. It does not need a fixed payer. -/
inductive Guarded (c : Binding n) : Snapshot P n → List Receipt → Snapshot P n → Prop where
  | nil (s : Snapshot P n) : Guarded c s [] s
  | other {s t u : Snapshot P n} {rs : List Receipt} :
      Keeps s t → Guarded c t rs u → Guarded c s rs u
  | pay {s t u : Snapshot P n} {r : Receipt} {rs : List Receipt} :
      Payment c s r t → (∀ side, side ≠ r.payer → ¬Closed c s (r.id, side)) →
      Guarded c t rs u → Guarded c s (r :: rs) u

theorem Guarded.forget (run : Guarded c s rs t) : History c s rs t := by
  induction run with
  | nil => exact .nil _
  | other h _ ih => exact .other h ih
  | pay step _ _ ih => exact .pay step ih

theorem Guarded.excludes (run : Guarded c s rs t) {i side}
    (done : Closed c s (i, side)) : i ∉ rs.map Receipt.id := by
  induction run with
  | nil => simp
  | other keep _ ih => exact ih (keep.closed done)
  | @pay s t u r rs step guard _ ih =>
    obtain ⟨keep, fresh, _⟩ := step.once
    simp only [List.map_cons, List.mem_cons]
    rintro (eq | later)
    · subst i
      by_cases same : side = r.payer
      · subst side
        exact fresh done
      · exact guard _ same done
    · exact ih (keep.closed done) later

theorem Guarded.single (run : Guarded c s rs t) : (rs.map Receipt.id).Nodup := by
  induction run with
  | nil => simp
  | other _ _ ih => exact ih
  | pay step _ tail ih => exact List.nodup_cons.mpr ⟨tail.excludes step.once.2.2.1, ih⟩

/-! From the two public native entry points to observed settlement statuses. -/

/-- The id for a submission comes from the same decoded payload as the handler.
    A retry here is specifically the inbound target, never a refund. -/
inductive Attempt (e : Env P) : World (State P) → Nat → World (State P) → Prop where
  | submit {wire : Wire} {who network revision bytes proof payload w v}
      (run : (SubmitInbound.exec e wire who network revision bytes proof).run w = .ok ((), v))
      (decoded : wire.decode network revision bytes = some payload) :
      Attempt e w payload.id v
  | retry {wire who i w v}
      (run : (Settle.exec e wire who (.inbound i)).run w = .ok ((), v)) :
      Attempt e w i v

private theorem staging_kept {s t : State P} {i : Nat}
    (pending : ∀ m, s.inbound i = some m → m.status.isPending = true)
    (recorded : ∃ m, t.inbound i = some m)
    (others : ∀ j, j ≠ i → t.inbound j = s.inbound j)
    (unchanged : t.outbound = s.outbound) : Kept s t := by
  refine ⟨?_, ?_, fun _ o h => ⟨o, by rwa [unchanged], Nat.le_refl _, rfl, rfl⟩⟩
  · intro j m seen terminal
    by_cases same : j = i
    · subst j
      rw [pending m seen] at terminal
      contradiction
    · rwa [others j same]
  · intro j m seen
    by_cases same : j = i
    · exact same ▸ recorded
    · exact ⟨m, by rwa [others j same]⟩

private theorem stage_charge (wire : Wire) (who : AccountId) (i : Nat) (s : State P) :
    let t := Settle.charge wire who i s
    Kept s t ∧ t.routes = s.routes ∧ t.pol = s.pol ∧ t.feeSink = s.feeSink := by
  unfold Settle.charge
  cases seen : s.inbound i with
  | none => exact ⟨Kept.refl _, rfl, rfl, rfl⟩
  | some m =>
    dsimp only
    split
    · rename_i guard
      refine ⟨?_, rfl, rfl, rfl⟩
      apply staging_kept (i := i)
      · intro earlier previous
        have eq := Option.some.inj (previous.symm.trans seen)
        subst earlier
        simp only [Bool.and_eq_true] at guard
        exact guard.1.2
      · exact ⟨_, put_same ..⟩
      · intro j diff
        exact put_ne _ _ diff
      · rfl
    · exact ⟨Kept.refl _, rfl, rfl, rfl⟩

private theorem Attempt.stage {e : Env P} {w v i} (attempt : Attempt e w i v) :
    ∃ s b, Kept w.fam s ∧ s.routes = w.fam.routes ∧ s.pol = w.fam.pol ∧
      s.feeSink = w.fam.feeSink ∧ Settled e i {w with fam := s} v b := by
  cases attempt with
  | @submit wire who network revision bytes proof payload _ _ run decoded =>
    obtain ⟨_, ⟨_, p, b, read, done⟩, _⟩ := (SubmitInbound.ok_iff ..).mp run
    have eq := Option.some.inj (read.symm.trans decoded)
    subst payload
    obtain ⟨p', same, fresh, _⟩ := SubmitInbound.once run
    have eq := Option.some.inj (same.symm.trans read)
    subst p'
    refine ⟨SubmitInbound.proven wire who network revision proof p w.fam, b, ?_,
      rfl, rfl, rfl, done⟩
    apply staging_kept (i := p.id)
    · intro m seen
      rw [fresh] at seen
      contradiction
    · exact ⟨_, put_same ..⟩
    · intro j diff
      exact put_ne _ _ diff
    · rfl
  | @retry wire who _ _ _ run =>
    obtain ⟨keep, routes, pol, sink⟩ := stage_charge wire who i w.fam
    exact ⟨_, true, keep, routes, pol, sink, ((Settle.ok_iff ..).mp run).2.1⟩

private theorem release_decision {e : Env P} {w v : World (State P)} {i b row q}
    (done : Settled e i w v b) (seen : v.fam.inbound i = some row)
    (status : row.status = .released q) :
    ∃ m, w.fam.inbound i = some m ∧ row = {m with status := .released q} ∧
      ((q = 0 ∧ decideInbound e w.fam w.ledger i = .zero) ∨
        ∃ created cs, decideInbound e w.fam w.ledger i = .release created q cs) := by
  have allowed := settled_not_refused done
  obtain ⟨m, prior, _, ⟨pol, l, _, rfl⟩, _⟩ := done
  refine ⟨m, prior, ?_⟩
  cases h : decideInbound e w.fam w.ledger i
  · exact absurd h (allowed _)
  all_goals simp only [h, inboundAfter, claim_inbound, setIn, put_same, Option.some.injEq] at seen
  all_goals subst row
  all_goals simp at status
  all_goals subst q
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨_, _, rfl⟩⟩

/-- The released amount is the gross payout after any reconciliation. Use the
    recorded fee, including a self-claim fee update on retry. The fee
    and net credit may share a recipient, and either leg may be zero. Both
    legs pay `e.asset row.network`, whether or not that is XOR. -/
def Routed (e : Env P) (w v : World (State P)) (row : InRec) (q : Nat) : Prop :=
  let fee := min row.fee q
  let sink := if fee = 0 then none else w.fam.feeSink
  ∃ t a reg,
    let cs := credits a (q - fee) sink fee
    let created := if 0 < q - fee ∧ reg = false then some a else none
    w.fam.routes.get row.network = some t ∧
    e.classify w.fam.pol w.ledger row.recipient = some (.creditable a reg) ∧
    (fee ≠ 0 → sink ≠ none) ∧ (cs.map Prod.snd).sum = q ∧
    PaidAll e w.authz row.network t.escrow cs w.fam.pol
      (withAccounts w.ledger (newAccount (.release created q cs))) v.fam.pol v.ledger

/-- Observe a fresh positive terminal row immediately after a successful
    public handler. Recover the actual release decision and credited amounts
    from its execution, including staging before settlement. -/
theorem Attempt.released {e : Env P} {w v i row q}
    (attempt : Attempt e w i v) (seen : v.fam.inbound i = some row)
    (status : row.status = .released q) (positive : 0 < q) :
    Routed e w v row q ∧ ∃ s b created cs, Kept w.fam s ∧
      (settleInbound e i).run {w with fam := s} = .ok (b, v) ∧
      decideInbound e s w.ledger i = .release created q cs ∧ WithinLimit s i row q := by
  obtain ⟨s, b, kept, routes, pol, sink, settled⟩ := attempt.stage
  obtain ⟨m, prior, rfl, zero | ⟨created, cs, pay⟩⟩ := release_decision settled seen status
  · exact absurd zero.1 (Nat.ne_of_gt positive)
  have run := (settleInbound_ok ..).mpr settled
  refine ⟨?_, s, b, created, cs, kept, run, pay, (release_shape prior pay).1⟩
  obtain ⟨sum, m', t, prior', route, paid⟩ := route_credits run pay
  have eq := Option.some.inj (prior'.symm.trans prior)
  subst m'
  obtain ⟨_, a, reg, classified, present, rfl, rfl⟩ := release_shape prior pay
  refine ⟨t, a, reg, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [routes, pol, sink] at *
  all_goals assumption


/-- A successful submission must start absent. The retry case can instead
    start pending. Neither can endorse a previously terminal inbound. -/
theorem Attempt.fresh {e : Env P} {w v i}
    (attempt : Attempt e w i v) {row} (prior : w.fam.inbound i = some row) :
    row.status.isPending = true := by
  obtain ⟨s, b, kept, _, _, _, settled⟩ := attempt.stage
  obtain ⟨m, _, seen, pending, _⟩ := settled_record settled
  cases was : row.status.isPending with
  | true => rfl
  | false =>
    have same := Option.some.inj ((kept.inbound i row prior was).symm.trans seen)
    rw [same, pending] at was
    contradiction

/-- Count gross payments, omitting a release to the vault itself. -/
def pairRows (paid coin : AssetDefId) (i q amount : Nat) (recipient vault : Fin n) :
    List Receipt :=
  ⟨i, .route, paid, q * Sccp.unit⟩ ::
    if recipient = vault then [] else [⟨i, .vault, coin, amount⟩]

/-- Compose a positive native release and a successful local XOR inbound
    for the same canonical burn. A vault self-release consumes a lock without
    a second ledger payment. Any other local recipient yields two payments
    even if the amounts differ, and even if the route pays another asset.
    Comparing the XOR total needs a route that pays XOR. No equality of
    recipients across the two systems or independent enforcement of this
    audit is assumed. -/
theorem paired {e : Env P} {w v i row q} {p auth a b msg caller recipient}
    (attempt : Attempt e w i v) (seen : v.fam.inbound i = some row)
    (status : row.status = .released q) (positive : 0 < q)
    (localRun : Settlement.settle c.bridge p auth a msg = some b)
    (incoming : msg.direction = .receive caller recipient)
    (identity : msg.id = c.name i)
    (home : c.bridge.homeDomain (c.bridge.key msg.route) = 0)
    (asset : c.bridge.asset (c.bridge.key msg.route) = c.xor) :
    let k := c.bridge.key msg.route
    let vault := c.bridge.vault k
    let rows := pairRows (e.asset row.network) c.coin i q msg.amount recipient vault
    Routed e w v row q ∧ caller = p.proofAuthority ∧
    a.consumed (c.name i) = false ∧ b.consumed (c.name i) = true ∧
    b.locked k + msg.amount = a.locked k ∧ 0 < msg.amount ∧
    History c ⟨w.fam, a⟩ rows ⟨v.fam, b⟩ ∧
    (audit rows = true ↔ recipient = vault) ∧
    (b.ledger = a.ledger ↔ recipient = vault) ∧
    (recipient ≠ vault →
      b.ledger.balance c.xor vault + msg.amount = a.ledger.balance c.xor vault ∧
      b.ledger.balance c.xor recipient = a.ledger.balance c.xor recipient + msg.amount ∧
      b.ledger.supply c.xor = a.ledger.supply c.xor ∧
      (e.asset row.network = c.coin →
        q * Sccp.unit < total c.coin rows ∧ msg.amount < total c.coin rows)) := by
  obtain ⟨routed, s, done, created, cs, kept, run, release, _⟩ := attempt.released seen status positive
  obtain ⟨m, prior, same, _⟩ := release_decision ((settleInbound_ok ..).mp run) seen status
  have network : m.network = row.network := (congrArg InRec.network same).symm
  clear same
  obtain ⟨authority, fresh, consumed, _⟩ := Settlement.incoming_guard localRun incoming
  have localPos := (Settlement.route_guard localRun).2.2.2
  rw [identity] at fresh consumed
  refine ⟨routed, authority, fresh, consumed, ?_, localPos, ?_⟩
  · simpa [Settlement.localFlow, Settlement.Call.outgoing, incoming, home]
      using Settlement.locked_delta localRun (c.bridge.key msg.route)
  have stage : Keeps (n := n) ⟨w.fam, a⟩ ⟨s, a⟩ := ⟨kept, fun _ h => h⟩
  by_cases same : recipient = c.bridge.vault (c.bridge.key msg.route)
  · have unchanged : b.ledger = a.ledger := by
      simpa [home, same] using Settlement.inbound_exact localRun incoming
    have retirement : Keeps (n := n) ⟨v.fam, a⟩ ⟨v.fam, b⟩ := by
      refine ⟨Kept.refl _, fun j => ?_⟩
      exact (Settlement.monotone (.cons localRun (.nil _)) j 0).1
    rw [pairRows, if_pos same]
    have paid := Payment.route (c := c) (bridge := a) prior run release positive
    rw [network] at paid
    refine ⟨.other stage (.pay paid (.other retirement (.nil _))), ?_⟩
    simp [audit, same, unchanged]
  · obtain ⟨history, rejected, exceeds⟩ :=
      independent prior run release positive localRun incoming identity home asset same
    rw [network] at history rejected exceeds
    obtain ⟨debit, credit, supply⟩ := vault_credits localRun incoming home asset same
    have changed : b.ledger ≠ a.ledger := by
      intro eq
      rw [eq] at credit
      omega
    rw [pairRows, if_neg same]
    exact ⟨.other stage history, by simp [rejected, same], by simp [changed, same],
      fun _ => ⟨debit, credit, supply, exceeds⟩⟩


/-- Matching the total route credit and prohibiting a second payment
are independent checks. The local test uses the same ledger units and
packet as the compiled bridge proof under SoraSwap's pinned toolchain.
It compares numbers and cannot see the native asset. The premise that the
route pays XOR is what makes the match an equality of XOR amounts. -/
theorem reconciled {e : Env P} {w v i row q} {p auth a b msg caller recipient}
    (attempt : Attempt e w i v) (seen : v.fam.inbound i = some row)
    (status : row.status = .released q) (positive : 0 < q)
    (localRun : Settlement.settle c.bridge p auth a msg = some b)
    (incoming : msg.direction = .receive caller recipient)
    (identity : msg.id = c.name i)
    (home : c.bridge.homeDomain (c.bridge.key msg.route) = 0)
    (asset : c.bridge.asset (c.bridge.key msg.route) = c.xor)
    (coin : e.asset row.network = c.coin) :
    let k := c.bridge.key msg.route
    let vault := c.bridge.vault k
    let rows := pairRows (e.asset row.network) c.coin i q msg.amount recipient vault
    BridgeReconciliation.check c.bridge a b msg (q * Sccp.unit)
        (Settlement.operation c.bridge msg) = true ↔
      audit rows = true ∧ msg.amount = total c.coin (rows.take 1) := by
  have native : total c.coin ((pairRows (e.asset row.network) c.coin i q msg.amount recipient
      (c.bridge.vault (c.bridge.key msg.route))).take 1) = q * Sccp.unit := by
    simp [pairRows, total, coin]
  dsimp only
  rw [native]
  obtain ⟨_,_,_,_,_,_,_,one,_⟩ :=
    paired attempt seen status positive localRun incoming identity home asset
  exact (BridgeReconciliation.exact_amount localRun incoming home _).trans
    (and_congr_left fun _ => one.symm)

end SoraSwap.NativeSettlement

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSettlement.Payment.once, `SoraSwap.NativeSettlement.release_total,
      `SoraSwap.NativeSettlement.route_credits, `SoraSwap.NativeSettlement.vault_credits,
      `SoraSwap.NativeSettlement.History.separate, `SoraSwap.NativeSettlement.History.unique_iff,
      `SoraSwap.NativeSettlement.History.single, `SoraSwap.NativeSettlement.two_payers,
      `SoraSwap.NativeSettlement.independent, `SoraSwap.NativeSettlement.Guarded.forget,
      `SoraSwap.NativeSettlement.Guarded.single, `SoraSwap.NativeSettlement.Attempt.released,
      `SoraSwap.NativeSettlement.Attempt.fresh, `SoraSwap.NativeSettlement.paired,
      `SoraSwap.NativeSettlement.reconciled] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked joint settlement conditions against the native SCCP and vault models"
