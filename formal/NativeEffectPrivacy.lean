/- SPDX-License-Identifier: Apache-2.0 -/
import NativeAdmissions

/-!
What does the offline effect check observe? Hold the complete trace and
the expected journal fixed. Its decision only depends on the balances,
recipient accounts, supplies and numeric specs read by the event kernels
and the auxiliary limits on touched keys. This covers rejected replays.
-/
namespace SoraSwap.NativeEffectPrivacy

open Iroha (AssetDefId LedgerEvent AssetKey Err replay touchedKeys)
open NativeEffects (Segment trace)
open NativePosting (full mark auxiliary Tagged)
open NativeAdmissions (recipient)

def specRead : LedgerEvent → Option AssetDefId
  | .move src _ _ | .burn src _ | .mint src _ => some src.definition
  | .define d _ | .retire d => some d
  | _ => none

def supplyRead : LedgerEvent → Option AssetDefId
  | .mint k _ | .burn k _ => some k.definition
  | _ => none

structure Agree (es : List LedgerEvent) (l r : Iroha.Ledger) : Prop where
  bal : ∀ k ∈ touchedKeys es, l.bal k = r.bal k
  spec : ∀ e ∈ es, ∀ d, specRead e = some d → l.spec d = r.spec d
  supply : ∀ e ∈ es, ∀ d, supplyRead e = some d → l.supply d = r.supply d
  account : ∀ e ∈ es, ∀ a, recipient e = some a → l.account a = r.account a

variable {es : List LedgerEvent} {l r : Iroha.Ledger} {e : LedgerEvent}

theorem Agree.amount (h : Agree es l r) {k} (mem : k ∈ touchedKeys es) :
    l.amount k = r.amount k := congrArg (·.getD 0) (h.bal k mem)

theorem Agree.setBal (h : Agree es l r) (key : AssetKey) (value : Option Nat) :
    Agree es (l.setBal key value) (r.setBal key value) := by
  refine ⟨?_, h.spec, h.supply, h.account⟩
  intro k mem
  simp only [Iroha.Ledger.setBal, h.bal k mem]

theorem Agree.setDebited (h : Agree es l r) (key : AssetKey) (q : Nat) :
    Agree es (l.setDebited key q) (r.setDebited key q) := h.setBal key _

theorem Agree.setSupply (h : Agree es l r) (key : AssetDefId) (value : Nat) :
    Agree es (l.setSupply key value) (r.setSupply key value) := by
  refine ⟨h.bal, h.spec, ?_, h.account⟩
  intro x mem d seen
  simp only [Iroha.Ledger.setSupply, h.supply x mem d seen]

def Result (es : List LedgerEvent) :
    Except Err Iroha.Ledger → Except Err Iroha.Ledger → Prop
  | .ok a, .ok b => Agree es a b
  | .error a, .error b => a = b
  | _, _ => False

theorem action (h : Agree es l r) (mem : e ∈ es) :
    Result es (e.apply l) (e.apply r) := by
  have touched (k : AssetKey) (seen : k ∈ e.touched) : k ∈ touchedKeys es :=
    List.mem_flatMap.mpr ⟨e,mem,seen⟩
  cases e with
  | account a p =>
    refine ⟨h.bal,h.spec,h.supply,?_⟩
    intro x present b seen
    simp only [h.account x present b seen]
  | define d spec =>
    simp only [LedgerEvent.apply, h.spec _ mem d rfl]
    split
    · rfl
    · refine ⟨h.bal,?_,h.supply,h.account⟩
      intro x present b seen
      simp only [h.spec x present b seen]
  | retire d =>
    simp only [LedgerEvent.apply, h.spec _ mem d rfl]
    split
    · rfl
    · refine ⟨?_,?_,?_,h.account⟩
      · intro k seen
        simp only [h.bal k seen]
      · intro x present b seen
        simp only [h.spec x present b seen]
      · intro x present b seen
        simp only [h.supply x present b seen]
  | relocate src dst =>
    simp only [LedgerEvent.apply, Iroha.Ledger.relocate,
      h.bal src (touched _ (.head _)), h.bal dst (touched _ (.tail _ (.head _)))]
    repeat' first | rfl | exact (h.setBal _ _).setBal _ _ | split
  | burn src q =>
    simp only [LedgerEvent.apply, Iroha.Ledger.burn, h.spec _ mem src.definition rfl,
      h.bal src (touched _ (.head _)), h.supply _ mem src.definition rfl]
    repeat' first | rfl | exact (h.setDebited _ _).setSupply _ _ | split
  | mint dst q =>
    simp only [LedgerEvent.apply, Iroha.Ledger.mint, h.spec _ mem dst.definition rfl,
      h.account _ mem dst.account rfl, h.amount (touched dst (.head _)),
      h.supply _ mem dst.definition rfl]
    repeat' first | rfl | exact (h.setBal _ _).setSupply _ _ | split
  | move src dst q =>
    simp only [LedgerEvent.apply, Iroha.Ledger.move, h.spec _ mem src.definition rfl,
      h.bal src (touched _ (.head _)), h.account _ mem dst.account rfl,
      h.amount (touched dst (.tail _ (.head _)))]
    repeat' first | rfl | exact h.setBal _ _ | exact (h.setDebited _ _).setBal _ _ | split

theorem outcomes (h : Agree es l r) (todo : List LedgerEvent) (seen : ∀ x ∈ todo, x ∈ es) :
    Result es (replay todo l) (replay todo r) := by
  induction todo generalizing l r with
  | nil => exact h
  | cons x xs ih =>
    have step := action h (seen x (.head _))
    simp only [replay]
    cases left : x.apply l <;> cases right : x.apply r <;>
      rw [left,right] at step
    · exact step
    · contradiction
    · contradiction
    · exact ih step (fun y mem => seen y (.tail _ mem))

theorem amount (h : Agree es l r) (mem : e ∈ es) (k : AssetKey) :
    Native.debit l k e = Native.debit r k e ∧ Native.credit l k e = Native.credit r k e := by
  cases e with
  | relocate src dst =>
    have touched : src ∈ touchedKeys es := List.mem_flatMap.mpr ⟨_,mem,.head _⟩
    simp only [Native.debit, Native.credit, h.amount touched, and_self]
  | _ => exact ⟨rfl,rfl⟩

theorem charges (h : Agree es l r) (xs : List Tagged) (seen : ∀ x ∈ full xs, x ∈ es)
    (k : AssetKey) :
    auxiliary Native.debit k l xs = auxiliary Native.debit k r xs ∧
    auxiliary Native.credit k l xs = auxiliary Native.credit k r xs := by
  induction xs generalizing l r with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    have mem := seen e (.head _)
    have step := action h mem
    have same := amount h mem k
    simp only [auxiliary]
    cases left : e.apply l <;> cases right : e.apply r <;>
      rw [left,right] at step
    · exact ⟨rfl,rfl⟩
    · contradiction
    · contradiction
    · obtain ⟨d,c⟩ := ih step (fun y present => seen y (.tail _ present))
      simp only [same.1,same.2,d,c,and_self]

/-- No equality of unrelated accounts, balances, specs, supplies or fee
    ceilings is needed. Even the refusal class of replay is preserved. -/
theorem independent (rows : List Segment) (expected : List LedgerEvent)
    (h : Agree (trace rows) l r) {a b : AssetKey → Nat}
    (limits : ∀ k ∈ touchedKeys (trace rows), a k = b k) :
    NativeEffectCheck.check l rows expected a = NativeEffectCheck.check r rows expected b := by
  have run := outcomes h _ (fun _ mem => mem)
  unfold NativeEffectCheck.check
  cases left : replay (trace rows) l <;> cases right : replay (trace rows) r <;>
    rw [left,right] at run
  · contradiction
  · contradiction
  · have same := charges h (mark rows) (by rw [NativePosting.full_mark]; exact fun _ mem => mem)
    simp only
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, decide_eq_true_eq]
    constructor
    · intro ok k mem
      rw [← limits k mem, ← (same k).1]
      exact ok k mem
    · intro ok k mem
      rw [limits k mem, (same k).1]
      exact ok k mem

end SoraSwap.NativeEffectPrivacy

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeEffectPrivacy.action, `SoraSwap.NativeEffectPrivacy.outcomes,
      `SoraSwap.NativeEffectPrivacy.amount, `SoraSwap.NativeEffectPrivacy.charges,
      `SoraSwap.NativeEffectPrivacy.independent] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked independence from unrelated ledger entries on accepted and rejected traces"
