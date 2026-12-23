/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionSettlement
import SoraSwap.BrowserHistory

/-!
Replay settlement requests for a single auction order against the principal
ledger. Assume the same archived epoch, order identity and prefix, no other
ledger activity, and the atomic transaction semantics of AuctionSettlement.
The optional signature tag records the request. Admission is a separate input.
-/
namespace SoraSwap.AuctionJournal

open AuctionSettlement (Slot Epoch Receipt Effects)
open AuctionSettlement.Projection
open AssetAccess (Entry Reach approved origins)
open SignedHistory (Call Row log)
open Ledger (State Asset)
open AssetTrace (Mapped execute)

variable {n : Nat}

def root := "batch_amm.epoch_auction.settle_order"

structure Market (n : Nat) where
  epoch : Epoch
  prefixSlots : List Slot
  owner : Fin n
  vault : Fin n
  base : Asset
  quote : Asset

structure Attempt (n : Nat) where
  caller : Fin n
  auth : Ledger.Admit n
  tag : Option CanonicalRequest.Accepted

structure Result (n : Nat) where
  slot : Slot
  ledger : State n
  calls : List (Call n)

def settleAt (m : Market n) (s : State n) (o : Slot) (a : Attempt n) :=
  settle a.auth s m.epoch o m.prefixSlots a.caller m.owner m.vault m.base m.quote

def payout (m : Market n) (o : Slot) := receipt o (fill m.epoch o m.prefixSlots)

def legs (m : Market n) (o : Slot) (a : Attempt n) :=
  transfers m.epoch o (payout m o) m.vault a.caller m.base m.quote

/-- Preserve the full proposed transfer list if the contract reached
    the ledger, even when the last transfer was refused. -/
def call (e : Entry) (m : Market n) (o : Slot) (a : Attempt n) : Call n :=
  let ops := legs m o a
  let allowed := m.epoch.status = 2 ∧ m.owner = a.caller ∧ o.status = 1 ∧
    affordableCheck m.epoch o m.prefixSlots = true
  ⟨⟨e, a.auth, if allowed ∧ (m.vault ≠ a.caller ∨ ops.isEmpty) then ops else []⟩, a.tag⟩

def process (e : Entry) (m : Market n) (s : State n) (o : Slot) :
    List (Attempt n) → Result n
  | [] => ⟨o, s, []⟩
  | a :: rest =>
    let next := AuctionSettlement.commit a.auth s m.epoch o m.prefixSlots
      a.caller m.owner m.vault m.base m.quote
    let later := process e m next.2 next.1 rest
    { later with calls := call e m o a :: later.calls }

variable {e : Entry} {m : Market n} {s : State n} {o : Slot} {a : Attempt n}
  {xs : List (Attempt n)}

def rows (e : Entry) (m : Market n) (o : Slot) (a : Attempt n) :=
  (legs m o a).map (Row.mk a.tag e)

/-- Compare the public call's actual ledger outcome on both paths.
    An admitted first leg followed by a denied refund leaves the same
    committed journal as a failed gate. -/
theorem step (e : Entry) (m : Market n) (s : State n) (o : Slot)
    (a : Attempt n) :
    let x := call e m o a
    match settleAt m s o a with
    | none =>
        Ledger.commit a.auth s x.inv.ops = s ∧
        ∀ tail, log s (x :: tail) = log s tail
    | some (r,t) =>
        r = payout m o ∧ Ledger.commit a.auth s x.inv.ops = t ∧
        ∀ tail, log s (x :: tail) = rows e m o a ++ log t tail := by
  let guard := m.epoch.status = 2 ∧ m.owner = a.caller ∧ o.status = 1 ∧
    affordableCheck m.epoch o m.prefixSlots = true
  by_cases h : guard
  · by_cases distinct : m.vault ≠ a.caller ∨ (legs m o a).isEmpty = true
    · unfold guard at h
      have yes := And.intro h distinct
      change (m.vault ≠ a.caller ∨ (transfers m.epoch o
        (receipt o (fill m.epoch o m.prefixSlots)) m.vault a.caller m.base m.quote).isEmpty = true) at distinct
      simp only [settleAt, settle, ite_eq_left h, ite_eq_left distinct, call, ite_eq_left yes]
      cases ran : Ledger.run a.auth s (legs m o a) <;>
        unfold legs payout at ran <;>
        simp [Ledger.commit, log, rows, legs, payout, ran]
    · unfold guard at h
      unfold legs payout at distinct
      simp only [settleAt, settle, call, legs, payout, h, distinct, true_and, ite_true, ite_false]
      exact ⟨rfl, fun _ => rfl⟩
  · unfold guard at h
    simp only [settleAt, settle, call, h, false_and, ite_false]
    exact ⟨rfl, fun _ => rfl⟩

private theorem failed (e : Entry) (h : settleAt m s o a = none) :
    process e m s o (a :: xs) =
      { process e m s o xs with calls := call e m o a :: (process e m s o xs).calls } := by
  unfold settleAt at h
  simp only [process, AuctionSettlement.commit, h]

private theorem stopped (e : Entry) (done : o.status = 3) (xs : List (Attempt n)) :
    let y := process e m s o xs
    y.slot = o ∧ y.ledger = s ∧ execute s (y.calls.map Call.inv) = s ∧ log s y.calls = [] := by
  induction xs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons a rest ih =>
    have bad : settleAt m s o a = none := by simp [settleAt, settle, done]
    have fact := step e m s o a
    rw [bad] at fact
    rw [failed e bad]
    obtain ⟨slot, ledger, runs, empty⟩ := ih
    refine ⟨slot, ledger, ?_, (fact.2 _).trans empty⟩
    simp only [List.map_cons, execute]
    change execute (Ledger.commit a.auth s (call e m o a).inv.ops) _ = _
    rw [fact.1]
    exact runs

/-- Every attempt either failed or there was a first successful request.
    The latter accounts for the entire journal and final ledger. -/
def Outcome (e : Entry) (m : Market n) (s : State n) (o : Slot)
    (xs : List (Attempt n)) (y : Result n) : Prop :=
  (y.slot = o ∧ y.ledger = s ∧ log s y.calls = [] ∧
    ∀ a ∈ xs, settleAt m s o a = none) ∨
  ∃ before a after, xs = before ++ a :: after ∧
    (∀ b ∈ before, settleAt m s o b = none) ∧
    settleAt m s o a = some (payout m o, y.ledger) ∧
    a.caller = m.owner ∧ m.owner ≠ m.vault ∧ o.status = 1 ∧
    y.slot = {o with status := 3} ∧
    Effects s y.ledger m.vault m.owner m.base m.quote m.epoch o m.prefixSlots (payout m o) ∧
    log s y.calls = rows e m o a ∧
    (log s y.calls).length ∈ [1, 2] ∧
    ∀ b, settleAt m y.ledger y.slot b = none

theorem count (e : Entry) (m : Market n) (a : Attempt n) (positive : 0 < o.amount) :
    (rows e m o a).length ∈ [1, 2] := by
  have paid := AuctionSettlement.payment_required m.epoch o m.prefixSlots positive
    m.vault a.caller m.base m.quote
  have nonempty : legs m o a ≠ [] := by
    intro empty
    change (legs m o a).isEmpty = false at paid
    simp [empty] at paid
  have bound (asset amount) : (leg m.vault a.caller asset amount).length ≤ 1 := by
    unfold leg
    split <;> simp
  have upper : (legs m o a).length ≤ 2 := by
    unfold legs transfers
    split <;> rw [List.length_append] <;> exact Nat.add_le_add (bound ..) (bound ..)
  have lower := List.length_pos_iff.mpr nonempty
  simp only [rows, List.length_map, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem history (e : Entry) (m : Market n) (s : State n) (o : Slot)
    (positive : 0 < o.amount) (different : m.base ≠ m.quote) (xs : List (Attempt n)) :
    let y := process e m s o xs
    execute s (y.calls.map Call.inv) = y.ledger ∧ Outcome e m s o xs y := by
  induction xs with
  | nil => exact ⟨rfl, .inl ⟨rfl, rfl, rfl, by simp⟩⟩
  | cons a rest ih =>
    have fact := step e m s o a
    cases recd : settleAt m s o a with
    | none =>
      rw [recd] at fact
      rw [failed e recd]
      constructor
      · simp only [List.map_cons, execute]
        change execute (Ledger.commit a.auth s (call e m o a).inv.ops) _ = _
        rw [fact.1]
        exact ih.1
      · unfold Outcome
        simp only [fact.2]
        rcases ih.2 with ⟨slot, ledger, empty, bad⟩ |
            ⟨before, b, after, sub, bad, ok⟩
        · exact .inl ⟨slot, ledger, empty, by rw [List.forall_mem_cons]; exact ⟨recd, bad⟩⟩
        · exact .inr ⟨a :: before, b, after, by simp [sub], by rw [List.forall_mem_cons]; exact ⟨recd, bad⟩, ok⟩
    | some pair =>
      obtain ⟨r,t⟩ := pair
      rw [recd] at fact
      obtain ⟨rfl, move, written⟩ := fact
      unfold settleAt at recd
      obtain ⟨_, caller, vault, active, status, impact, _⟩ :=
        AuctionSettlement.settlement positive different recd
      let terminal := {o with status := 3}
      obtain ⟨slot, ledger, run, empty⟩ :=
        stopped (s := t) (m := m) (o := terminal) e rfl rest
      have same : process e m s o (a :: rest) =
          {process e m t terminal rest with calls := call e m o a :: (process e m t terminal rest).calls} := by
        simp only [process, AuctionSettlement.commit, recd, status, terminal]
      rw [same]
      unfold Outcome
      simp only [slot, ledger]
      constructor
      · simp only [List.map_cons, execute]
        change execute (Ledger.commit a.auth s (call e m o a).inv.ops) _ = _
        rw [move]
        exact run
      · refine .inr ⟨[], a, rest, rfl, by simp, recd, caller.symm, Ne.symm vault, active,
          rfl, impact, ?_, ?_, ?_⟩
        · rw [written, empty, List.append_nil]
        · rw [written, empty, List.append_nil]
          exact count e m a positive
        · intro b
          simp [settleAt, settle, terminal]

theorem onlyTransfer {op : Ledger.Op n} (hit : op ∈ (call e m o a).inv.ops) :
    AssetTrace.kind op.action = .transfer := by
  have mem : op ∈ legs m o a := by
    simp only [call] at hit
    split at hit
    · exact hit
    · contradiction
  have one (asset amount) (h : op ∈ leg m.vault a.caller asset amount) :
      AssetTrace.kind op.action = .transfer := by
    unfold leg at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      rfl
    · contradiction
  unfold legs transfers at mem
  split at mem <;> rcases List.mem_append.mp mem with h | h <;> exact one _ _ h

private theorem proposed {x : Call n} (hit : x ∈ (process e m s o xs).calls) :
    ∃ a ∈ xs, ∃ slot, x = call e m slot a := by
  induction xs generalizing s o with
  | nil => contradiction
  | cons a rest ih =>
    rw [process] at hit
    rcases List.mem_cons.mp hit with head | tail
    · exact ⟨a, List.mem_cons_self, o, head⟩
    · obtain ⟨b, mem, slot, eq⟩ := ih tail
      exact ⟨b, List.mem_cons_of_mem _ mem, slot, eq⟩

/-- Derive transfer reachability from the public root inventory.
    The ledger correspondence and balances are independent of the origin
    of the requests. Explaining their signatures requires the routing and
    complete release history premises of BrowserHistory. -/
def Checked (entries : List Entry) : Prop :=
  ∃ e ∈ entries, e.name = root ∧
    ∀ {n} (m : Market n) (s : State n) (o : Slot) (xs : List (Attempt n)),
      0 < o.amount → m.base ≠ m.quote →
      let y := process e m s o xs
      execute s (y.calls.map Call.inv) = y.ledger ∧ Outcome e m s o xs y ∧
      Mapped entries (y.calls.map Call.inv) ∧
      (Ledger.Backed s → Ledger.Backed y.ledger) ∧
      SignedHistory.Balanced s y.ledger (log s y.calls) ∧
      ∀ {c} (ch : SignedHistory.Channel c) (events : List (BrowserSubmission.Event c)),
        ch.events = events.map BrowserSubmission.Event.project →
        (∀ a ∈ xs, ∀ r, a.tag = some r → SignedHistory.Routed ch e r) →
        BrowserHistory.Loss entries ch events s y.calls ∧
        ∀ row ∈ log s y.calls, AssetTrace.Attributed entries row.entry row.op ∧
          ∀ r, row.tag = some r → BrowserHistory.Explained ch events row.entry r

theorem checked {entries : List Entry} (pass : approved entries)
    (included : root ∈ origins entries .transfer) : Checked entries := by
  obtain ⟨e,mem,name,reaches⟩ := (AssetAccess.origins_iff _).mp included
  refine ⟨e, mem, name, ?_⟩
  intro n m s o xs positive different
  let y := process e m s o xs
  obtain ⟨runs,outcome⟩ := history e m s o positive different xs
  have mapped : Mapped entries (y.calls.map Call.inv) := by
    intro inv hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hit
    obtain ⟨a,_,slot,rfl⟩ := proposed hx
    refine ⟨mem, fun op h => ?_⟩
    rw [onlyTransfer h]
    exact reaches
  refine ⟨runs, outcome, mapped, ?_, ?_, ?_⟩
  · intro start
    rw [← runs]
    exact AssetTrace.backed start _
  · rw [← runs]
    exact SignedHistory.balances s _
  · intro c ch events complete routes
    apply BrowserHistory.checked pass ch events s y.calls complete mapped
    intro x hit r tag
    obtain ⟨a,mem,slot,rfl⟩ := proposed hit
    exact routes a mem r tag

end SoraSwap.AuctionJournal
