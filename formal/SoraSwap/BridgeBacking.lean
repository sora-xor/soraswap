/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgePayments

/-!
Count every key once, even when different keys and different routes
refer to the same custody account and ledger asset. Keys are obtained
from the actual registration events in the successful history.
-/
namespace SoraSwap.BridgePublic
open Ledger (Asset)
variable {n : Nat} {s t u : View n} {e : Event n} {es : List (Event n)}
  {ks : List Nat} {k : Nat}

def Event.listing : Event n → Option Nat
  | .register _ k _ _ _ => some k
  | _ => none

theorem Step.listed (step : Step s t e) (k : Nat) :
    (t.hasAsset k = true ↔ s.hasAsset k = true ∨ e.listing = some k) ∧
    (e.listing = some k → ¬ s.hasAsset k = true) := by
  cases step with
  | @register a i c d z h =>
    by_cases eq : k = i
    · subst k
      simp [Event.listing,h.fresh,h.created.1]
    simp [Event.listing,h.entries k eq,Ne.symm eq]
  | _ =>
    rename_i h
    simp [Event.listing,h.entries]

theorem Trace.listings (h : Trace s es t) :
    (es.filterMap Event.listing).Nodup ∧ ∀ k,
    (t.hasAsset k = true ↔ s.hasAsset k = true ∨ k ∈ es.filterMap Event.listing) ∧
    (k ∈ es.filterMap Event.listing → ¬ s.hasAsset k = true) := by
  induction h with
  | nil => simp
  | @cons s m t e es step tail ih =>
    have mem : ∀ k, k ∈ (e :: es).filterMap Event.listing ↔
        e.listing = some k ∨ k ∈ es.filterMap Event.listing := by
      intro k
      cases eq : e.listing <;> simp [eq,eq_comm]
    constructor
    · cases eq : e.listing with
      | none => simpa [List.filterMap_cons,eq] using ih.1
      | some i =>
        have listed := (step.listed i).1.mpr (.inr eq)
        have fresh : i ∉ es.filterMap Event.listing := fun hi => (ih.2 i).2 hi listed
        simp [eq,fresh,ih.1]
    · intro i
      rw [mem,(ih.2 i).1,(step.listed i).1,or_assoc]
      refine ⟨Iff.rfl,?_⟩
      rintro (first | rest) old
      · exact (step.listed i).2 first old
      exact (ih.2 i).2 rest ((step.listed i).1.mpr (.inl old))

def View.held (u s : View n) (who : Fin n) (c : Asset) (ks : List Nat) : Int :=
  (ks.map fun k => if who = u.vault k ∧ c = u.asset k then s.locked k else 0).sum

theorem View.single (u : View n) (who : Fin n) (c : Asset)
    (unique : ks.Nodup) (hit : k ∈ ks) (fixed : ∀ i, i ≠ k → t.locked i = s.locked i) :
    u.held t who c ks = u.held s who c ks +
      (if who = u.vault k ∧ c = u.asset k then t.locked k - s.locked k else 0) := by
  induction ks with
  | nil => contradiction
  | cons i is ih =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp unique
    simp only [View.held,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hit with eq | later
    · subst i
      have other : (is.map fun i => if who = u.vault i ∧ c = u.asset i then t.locked i else 0) =
          (is.map fun i => if who = u.vault i ∧ c = u.asset i then s.locked i else 0) := by
        apply List.map_congr_left
        intro i mem
        rw [fixed i (by rintro rfl; contradiction)]
      rw [other]
      split <;> omega
    · have rest := ih distinct later
      unfold View.held at rest
      rw [rest,fixed i (by rintro rfl; contradiction)]
      omega

theorem Step.held (h : Step s t e) (ready : Ready s) (later : Permanent t u)
    (unique : ks.Nodup) (all : ∀ k, u.hasAsset k = true → k ∈ ks) (who : Fin n) (c : Asset) :
    u.held t who c ks = u.held s who c ks + u.reserveDelta who c e := by
  have next := h.ready ready
  cases h with
  | @send a r i j q z h =>
    have now := ready.resolve h.active.1 h.toPermanent
    have close := next.resolve now.present later
    have hit := all _ (later.listed _ (next.linked r now.present).listed).1.1.1
    rw [View.single u who c unique hit h.reserves]
    have domain := close.domain
    rw [close.key] at domain
    by_cases same : who = u.vault (t.key r) ∧ c = u.asset (t.key r)
    · simp only [View.reserveDelta,close.key,domain,same,true_and,↓reduceIte]
      rw [h.lock,now.key]
      split <;> omega
    simp [View.reserveDelta,close.key,same]
  | @receive a r i x q h =>
    have now := ready.resolve h.active.1 h.toPermanent
    have close := next.resolve now.present later
    have hit := all _ (later.listed _ (next.linked r now.present).listed).1.1.1
    rw [View.single u who c unique hit h.reserves]
    have domain := close.domain
    rw [close.key] at domain
    by_cases same : who = u.vault (t.key r) ∧ c = u.asset (t.key r)
    · simp only [View.reserveDelta,close.key,domain,same,true_and,↓reduceIte]
      rw [h.lock,now.key]
      split <;> omega
    simp [View.reserveDelta,close.key,same]
  | _ =>
    rename_i h
    simp [View.held,h.reserves,View.reserveDelta]

theorem Trace.held (h : Trace s es t) (ready : Ready s) (later : Permanent t u)
    (unique : ks.Nodup) (all : ∀ k, u.hasAsset k = true → k ∈ ks) (who : Fin n) (c : Asset) :
    u.held t who c ks = u.held s who c ks + (es.map (u.reserveDelta who c)).sum := by
  induction h with
  | nil => simp
  | cons step tail ih =>
    rw [ih (step.ready ready) later,step.held ready (tail.permanent.trans later) unique all]
    simp [Int.add_assoc]

/-- Self-payment to the treasury is free. A send can debit only its actor.
    Include foreign burns here even when a global query cannot see them. -/
def View.spends (u : View n) (who : Fin n) (c : Asset) : Event n → Prop
  | .register a _ _ _ _ => who = a ∧ c = u.feeAsset ∧ who ≠ u.treasury ∧ 0 < u.fee
  | .send a r _ _ _ _ => who = a ∧ c = u.asset (u.key r)
  | _ => False

theorem Step.credit (h : Step s t e) (u : View n) (who : Fin n) (c : Asset) (visible : Bool)
    (safe : ¬ u.spends who c e) : 0 ≤ u.freeDelta who c visible e := by
  cases h with
  | register h =>
    simp only [View.spends] at safe
    simp only [View.freeDelta]
    split <;> split <;> grind
  | send h =>
    simp only [View.spends] at safe
    simp [View.freeDelta,safe]
  | receive h =>
    have pos := h.safe.2
    simp only [View.freeDelta]
    split <;> omega
  | _ => simp [View.freeDelta]

theorem Trace.surplus (h : Trace s es t) (ready : Ready s) (later : Permanent t u)
    (unique : ks.Nodup) (all : ∀ k, u.hasAsset k = true → k ∈ ks) (who : Fin n) (c : Asset)
    (safe : ∀ e ∈ es, ¬ u.spends who c e) :
    s.balance c who - u.held s who c ks ≤ t.balance c who - u.held t who c ks := by
  induction h with
  | nil => exact Int.le_refl _
  | @cons s m t e es step tail ih =>
    obtain ⟨visible,pay⟩ := step.paid ready (tail.permanent.trans later)
    have credit := step.credit u who c visible (safe e (by simp))
    have custody := step.held ready (tail.permanent.trans later) unique all who c
    apply Int.le_trans _ (ih (step.ready ready) later (fun e mem => safe e (List.mem_cons_of_mem _ mem)))
    rw [pay,custody]
    omega

variable {v : View n} {a b x g : Fin n} {coin : Asset} {fee : Int}

theorem Init.zero (init : Init v s a coin b fee x g) (u : View n) (who : Fin n) (c : Asset)
    (keys : List Nat) : View.held u s who c keys = 0 := by
  induction keys with
  | nil => rfl
  | cons i is ih =>
    unfold View.held at *
    simp [ih,(init.reserve i).1]

theorem Init.all_keys (init : Init v s a coin b fee x g) (h : Trace s es t) (k : Nat) :
    t.hasAsset k = true ↔ k ∈ es.filterMap Event.listing := by
  simpa [(init.assets k).1] using (h.listings.2 k).1

/-- Exact balance surplus includes fees, self-addressed releases, credits,
    debits and visible foreign mint/burn. No assumptions about vault actors. -/
theorem Init.surplus (init : Init v s a coin b fee x g) (h : Trace s es t) :
    ∃ log : List (Event n × Bool), log.map Prod.fst = es ∧
    ∀ who c, t.balance c who - View.held t t who c (es.filterMap Event.listing) =
      v.balance c who + (log.map fun row => t.freeDelta who c row.2 row.1).sum := by
  obtain ⟨log,order,paid⟩ := h.paid init.ready (Trace.nil.permanent)
  refine ⟨log,order,fun who c => ?_⟩
  have custody := h.held init.ready (Trace.nil.permanent) h.listings.1
    (fun k => (init.all_keys h k).mp) who c
  rw [paid,custody,init.zero,init.balances]
  omega

theorem Init.backed (init : Init v s a coin b fee x g) (h : Trace s es t)
    (who : Fin n) (c : Asset) (opening : 0 ≤ v.balance c who)
    (safe : ∀ e ∈ es, ¬ t.spends who c e) :
    View.held t t who c (es.filterMap Event.listing) + v.balance c who ≤ t.balance c who ∧
    View.held t t who c (es.filterMap Event.listing) ≤ t.balance c who := by
  have eq := h.surplus init.ready (Trace.nil.permanent) h.listings.1
    (fun k => (init.all_keys h k).mp) who c safe
  rw [init.zero,init.balances] at eq
  omega

end SoraSwap.BridgePublic
