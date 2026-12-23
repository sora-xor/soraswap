/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Accounting
import SoraSwap.BridgeReplay
import SoraSwap.BridgeBacking

/-!
Host batch refinement. Project the fee payment at its actual position,
alongside each settlement. Under the host's own admission predicate and
the stated account indexing, a committed batch agrees on all supply
changes, every local payment and every fee. Unobserved foreign burns
and mints are reconciled explicitly.
-/
namespace SoraSwap.BridgePublic
open Ledger (Asset Action debit credit issued destroyed)
open Accounting (sumFor)
variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {l l' : Ledger.State n} {auth : Ledger.Admit n}

def View.queue (u : View n) (e : Event n) : Option (Ledger.Op n) :=
  match e with
  | .register a _ _ _ _ =>
    if a ≠ u.treasury ∧ 0 < u.fee then
      some ⟨u.feeAsset,.transfer a u.treasury u.fee.toNat⟩
    else none
  | _ => e.call.bind (Settlement.operation u.catalog)

def View.net (u : View n) (es : List (Event n)) (c : Asset) (gain loss : Action n → Nat) : Int :=
  (sumFor c gain (es.filterMap u.queue) : Int) - sumFor c loss (es.filterMap u.queue)

theorem View.net_append (u : View n) (xs ys : List (Event n)) (c : Asset)
    (gain loss : Action n → Nat) :
    u.net (xs ++ ys) c gain loss = u.net xs c gain loss + u.net ys c gain loss := by
  simp only [View.net,sumFor,List.filterMap_append,List.map_append,List.sum_append]
  omega

theorem Step.net (h : Step s t e) (ready : Ready s) (later : Permanent t u)
    (who : Fin n) (c : Asset) :
    u.net [e] c (Ledger.credit who) (debit who) = u.reserveDelta who c e + u.freeDelta who c true e ∧
    u.net [e] c issued destroyed = t.supply c - s.supply c := by
  have next := h.ready ready
  cases h with
  | @register a k coin d z h =>
    by_cases fee : 0 < u.fee
    · by_cases self : a = u.treasury
      · simp [View.net,View.queue,View.reserveDelta,View.freeDelta,
          self,h.supplies,sumFor]
      simp [View.net,View.queue,View.reserveDelta,View.freeDelta,
        self,fee,h.supplies,sumFor,Ledger.credit,debit,issued,destroyed]
      grind
    have free : ¬ u.fee > 0 := fee
    simp [View.net,View.queue,View.reserveDelta,View.freeDelta,
      free,h.supplies,sumFor]
  | @send a r i j q z h =>
    have row := next.resolve (ready.resolve h.active.1 h.toPermanent).present later
    have dom : u.catalog.homeDomain (u.catalog.key r) = 0 ↔ t.home (t.key r) = 0 :=
      row.localKey
    have coin : u.catalog.asset (u.catalog.key r) = t.coin r := row.asset
    have vault : u.catalog.vault (u.catalog.key r) = t.custody r := row.vault
    have positive := h.safe.2
    by_cases home : t.home (t.key r) = 0 <;>
      simp [View.net,View.queue,Event.call,Settlement.operation,coin,vault,dom,
        row.asset,row.vault,row.domain,View.reserveDelta,View.freeDelta,h.supplies,
        home,sumFor,Ledger.credit,debit,issued,destroyed] <;> grind
  | @receive a r i x q h =>
    have row := next.resolve (ready.resolve h.active.1 h.toPermanent).present later
    have dom : u.catalog.homeDomain (u.catalog.key r) = 0 ↔ t.home (t.key r) = 0 :=
      row.localKey
    have coin : u.catalog.asset (u.catalog.key r) = t.coin r := row.asset
    have vault : u.catalog.vault (u.catalog.key r) = t.custody r := row.vault
    have positive := h.safe.2
    by_cases home : t.home (t.key r) = 0 <;> by_cases same : x = t.custody r <;>
      simp [View.net,View.queue,Event.call,Settlement.operation,coin,vault,dom,
        row.asset,row.vault,row.domain,View.reserveDelta,View.freeDelta,h.supplies,
        same,home,sumFor,Ledger.credit,debit,issued,destroyed] <;> grind
  | _ =>
    rename_i h
    simp [View.net,View.queue,Event.call,List.filterMap_cons,View.reserveDelta,
      View.freeDelta,h.supplies,sumFor]

theorem Trace.net (h : Trace s es t) (ready : Ready s) (later : Permanent t u)
    (who : Fin n) (c : Asset) :
    u.net es c (Ledger.credit who) (debit who) =
      (es.map (u.reserveDelta who c)).sum + (es.map (u.freeDelta who c true)).sum ∧
    u.net es c issued destroyed = t.supply c - s.supply c := by
  induction h with
  | nil => simp [View.net,sumFor]
  | @cons s m t e es step tail ih =>
    obtain ⟨wallet,circulation⟩ := step.net ready (tail.permanent.trans later) who c
    obtain ⟨wallets,supplies⟩ := ih (step.ready ready) later
    rw [show e :: es = [e] ++ es from rfl,View.net_append,View.net_append]
    simp only [wallet,circulation,wallets,supplies,List.singleton_append,List.map_cons,List.sum_cons]
    omega

/-- The correction is zero for fees, transfers, administration and any
    foreign operation included in the balance query. -/
def View.unseen (u : View n) (who : Fin n) (c : Asset) (row : Event n × Bool) : Int :=
  u.freeDelta who c true row.1 - u.freeDelta who c row.2 row.1

def View.localOnly (u : View n) (e : Event n) : Prop :=
  ∀ call, e.call = some call → u.home (u.key call.route) = 0

theorem View.seen (u : View n) (who : Fin n) (c : Asset) (visible : Bool)
    (home : u.localOnly e) : u.unseen who c (e,visible) = 0 := by
  cases e <;> simp [View.localOnly,Event.call] at home <;> simp [View.unseen,View.freeDelta, *]

theorem View.unseen_sum (u : View n) (log : List (Event n × Bool)) (who : Fin n) (c : Asset) :
    (log.map (u.unseen who c)).sum =
      ((log.map Prod.fst).map (u.freeDelta who c true)).sum -
      (log.map fun row => u.freeDelta who c row.2 row.1).sum := by
  induction log with
  | nil => simp
  | cons head tail ih =>
    simp only [List.map_cons,List.sum_cons,ih,View.unseen]
    omega

theorem Trace.batch (h : Trace s es t) (ready : Ready s)
    (ran : Ledger.run auth l (es.filterMap t.queue) = some l') :
    ∃ log : List (Event n × Bool), log.map Prod.fst = es ∧ ∀ who c,
    (l'.balance c who : Int) - l.balance c who =
      t.balance c who - s.balance c who + (log.map (t.unseen who c)).sum ∧
    (l'.supply c : Int) - l.supply c = t.supply c - s.supply c := by
  obtain ⟨log,order,paid⟩ := h.paid ready (Trace.nil.permanent)
  refine ⟨log,order,fun who c => ?_⟩
  rw [View.unseen_sum,order,paid]
  obtain ⟨wallet,circulation⟩ := h.net ready (Trace.nil.permanent) who c
  obtain ⟨balance,supply⟩ := Accounting.exact_batch c who ran
  unfold View.net at wallet circulation
  omega

theorem Trace.local_batch (h : Trace s es t) (ready : Ready s)
    (ran : Ledger.run auth l (es.filterMap t.queue) = some l')
    (home : ∀ e ∈ es, t.localOnly e) (who : Fin n) (c : Asset) :
    (l'.balance c who : Int) - l.balance c who = t.balance c who - s.balance c who ∧
    (l'.supply c : Int) - l.supply c = t.supply c - s.supply c := by
  obtain ⟨log,order,exactly⟩ := h.batch ready ran
  have zero : (log.map (t.unseen who c)).sum = 0 := by
    suffices log.map (t.unseen who c) = log.map (fun _ => (0 : Int)) by
      rw [this]
      clear this
      generalize log = rows
      induction rows <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Int.zero_add]
    apply List.map_congr_left
    rintro ⟨e,visible⟩ mem
    exact t.seen who c visible (home e (by rw [← order]; exact List.mem_map_of_mem mem))
  simpa [zero] using exactly who c

theorem Trace.no_spend (h : Trace s es t) (u : View n) (who : Fin n) (c : Asset)
    (safe : ∀ e ∈ es, ¬ u.spends who c e) :
    0 ≤ (es.map (u.freeDelta who c true)).sum := by
  induction h with
  | nil => exact Int.le_refl _
  | cons step tail ih =>
    rw [List.map_cons,List.sum_cons]
    exact Int.add_nonneg (step.credit u who c _ (safe _ (by simp)))
      (ih (fun e mem => safe e (List.mem_cons_of_mem _ mem)))

/-- Host custody, including mixed local and foreign aliases, does not
    require the queued query to see every partition or match the initial
    ledger. Use the same account and asset indexing for the entire run. -/
theorem Init.host_backed {v : View n} {a b x g : Fin n} {coin : Asset} {fee : Int}
    (init : Init v s a coin b fee x g) (h : Trace s es t)
    (ran : Ledger.run auth l (es.filterMap t.queue) = some l')
    (who : Fin n) (c : Asset) (safe : ∀ e ∈ es, ¬ t.spends who c e) :
    View.held t t who c (es.filterMap Event.listing) + l.balance c who ≤ (l'.balance c who : Int) := by
  have custody := h.held init.ready (Trace.nil.permanent) h.listings.1
    (fun k => (init.all_keys h k).mp) who c
  rw [init.zero] at custody
  have wallet := (h.net init.ready (Trace.nil.permanent) who c).1
  have balance := (Accounting.exact_batch c who ran).1
  have nonnegative := h.no_spend t who c safe
  unfold View.net at wallet
  omega

theorem Trace.atomic (t : View n) (es : List (Event n)) (auth : Ledger.Admit n)
    (l : Ledger.State n) (backed : Ledger.Backed l) :
    Ledger.Backed (Ledger.commit auth l (es.filterMap t.queue)) ∧
    (Ledger.run auth l (es.filterMap t.queue) = none →
      Ledger.commit auth l (es.filterMap t.queue) = l) :=
  ⟨Ledger.batch_preserves _ _ backed,fun refused => by simp [Ledger.commit,refused]⟩

end SoraSwap.BridgePublic
