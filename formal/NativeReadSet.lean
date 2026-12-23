/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEffectPrivacy

/-!
A finite projection of the opening ledger for a public event list.
Its fields are exactly the static dependencies of NativeEffectPrivacy.Agree,
including absent rows. An early replay refusal may inspect even fewer rows.
The snapshot contains no functions and no reference to the original ledger.
-/
namespace SoraSwap.NativeReadSet

open Iroha (LedgerEvent AssetKey AssetDefId AccountId NumericSpec touchedKeys)
open NativeEffectPrivacy (Agree specRead supplyRead)
open NativeAdmissions (recipient)

structure Snapshot where
  bal : List (AssetKey × Option Nat)
  spec : List (AssetDefId × Option NumericSpec)
  supply : List (AssetDefId × Nat)
  account : List (AccountId × Bool)
  deriving DecidableEq, Repr

section Tables
variable {α β : Type} [DecidableEq α]

/-- Look up each required key once, in order of first appearance. -/
def select (keys : List α) (f : α → β) : List (α × β) :=
  keys.eraseDups.map fun k => (k,f k)

private theorem unique (ks : List α) : ks.eraseDups.Nodup := by
  cases ks with
  | nil => simp
  | cons k ks =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique _⟩
termination_by ks.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def Exact (keys : List α) (f : α → β) (entries : List (α × β)) : Prop :=
  (entries.map Prod.fst).Nodup ∧ ∀ k v, (k,v) ∈ entries ↔ k ∈ keys ∧ v = f k

theorem exact_select (keys : List α) (f : α → β) : Exact keys f (select keys f) := by
  constructor
  · simpa [select,Function.comp_def] using unique keys
  · intro k v
    constructor
    · intro mem
      obtain ⟨a,h,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ⟨List.mem_eraseDups.mp h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact List.mem_map.mpr ⟨k,List.mem_eraseDups.mpr h,rfl⟩

theorem lookup (keys : List α) (f : α → β) (k : α) :
    List.lookup k (select keys f) = if k ∈ keys then some (f k) else none := by
  have read (ks : List α) : List.lookup k (ks.map (fun x => (x,f x))) =
      if k ∈ ks then some (f k) else none := by
    induction ks with
    | nil => rfl
    | cons x xs ih =>
      by_cases eq : k = x
      · subst x
        simp
      · simp [List.lookup_cons,eq,beq_eq_false_iff_ne.mpr eq,ih]
  simpa [select] using read keys.eraseDups

theorem select_iff (keys : List α) (f g : α → β) :
    select keys f = select keys g ↔ ∀ k ∈ keys, f k = g k := by
  constructor
  · intro eq k mem
    have same := congrArg (List.lookup k) eq
    simpa only [lookup,ite_eq_left mem,Option.some.injEq] using same
  · intro h
    exact List.map_congr_left (fun k mem =>
      congrArg (Prod.mk k) (h k (List.mem_eraseDups.mp mem)))

end Tables

def take (es : List LedgerEvent) (l : Iroha.Ledger) : Snapshot where
  bal := select (touchedKeys es) l.bal
  spec := select (es.filterMap specRead) l.spec
  supply := select (es.filterMap supplyRead) l.supply
  account := select (es.filterMap recipient) l.account

/-- Restore a total lookup interface. Defaults for missing keys are
    independent of the source, even when that source had a positive balance. -/
def restore (s : Snapshot) : Iroha.Ledger where
  bal k := (s.bal.lookup k).getD none
  spec d := (s.spec.lookup d).getD none
  supply d := (s.supply.lookup d).getD 0
  account a := (s.account.lookup a).getD false

variable (es : List LedgerEvent) (l r : Iroha.Ledger)

/-- Every pair is justified by a required key. No needed pair is
    omitted and no key occurs twice in its respective field. -/
theorem support :
    Exact (touchedKeys es) l.bal (take es l).bal ∧
    Exact (es.filterMap specRead) l.spec (take es l).spec ∧
    Exact (es.filterMap supplyRead) l.supply (take es l).supply ∧
    Exact (es.filterMap recipient) l.account (take es l).account := by
  exact ⟨exact_select ..,exact_select ..,exact_select ..,exact_select ..⟩

theorem outside :
    (∀ k, k ∉ touchedKeys es → (restore (take es l)).bal k = none) ∧
    (∀ d, d ∉ es.filterMap specRead → (restore (take es l)).spec d = none) ∧
    (∀ d, d ∉ es.filterMap supplyRead → (restore (take es l)).supply d = 0) ∧
    (∀ a, a ∉ es.filterMap recipient → (restore (take es l)).account a = false) := by
  repeat' apply And.intro
  all_goals intro k h; simp only [take,restore,lookup,ite_eq_right h]; rfl

theorem agree : Agree es l (restore (take es l)) := by
  constructor
  · intro k h
    simp only [take,restore,lookup,ite_eq_left h]
    rfl
  all_goals
    intro e mem key needed
    simp only [take,restore,lookup,ite_eq_left (List.mem_filterMap.mpr ⟨e,mem,needed⟩)]
    rfl

/-- Equality is exact for this fixed list of events. Entries at every
    other key, and fields outside these four tables, are immaterial. -/
theorem iff : Agree es l r ↔ take es l = take es r := by
  constructor
  · intro h
    unfold take
    congr 1
    · exact (select_iff ..).mpr h.bal
    all_goals
      apply (select_iff ..).mpr
      intro k seen
      obtain ⟨e,mem,need⟩ := List.mem_filterMap.mp seen
      first | exact h.spec e mem k need | exact h.supply e mem k need | exact h.account e mem k need
  · intro eq
    have left := agree es l
    rw [eq] at left
    have right := agree es r
    exact ⟨fun k h => (left.bal k h).trans (right.bal k h).symm,
      fun e h d seen => (left.spec e h d seen).trans (right.spec e h d seen).symm,
      fun e h d seen => (left.supply e h d seen).trans (right.supply e h d seen).symm,
      fun e h a seen => (left.account e h a seen).trans (right.account e h a seen).symm⟩

theorem roundtrip : take es (restore (take es l)) = take es l := by
  exact ((iff es l _).mp (agree es l)).symm

private theorem fewer {α : Type} [DecidableEq α] (ks : List α) :
    ks.eraseDups.length ≤ ks.length := by
  cases ks with
  | nil => simp
  | cons k ks =>
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    exact Nat.succ_le_succ (Nat.le_trans (fewer _) (List.length_filter_le _ _))
termination_by ks.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- At most four pairs per event, counting all tables together. -/
theorem size :
    (take es l).bal.length + (take es l).spec.length +
    (take es l).supply.length + (take es l).account.length ≤ 4 * es.length := by
  simp only [take,select,List.length_map]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (fewer _) (fewer _)) (fewer _)) (fewer _)) ?_
  induction es with
  | nil => decide
  | cons e es ih =>
    cases e <;> simp only [touchedKeys,List.flatMap_cons,LedgerEvent.touched,
      List.length_append,List.length_cons,List.length_nil,List.filterMap_cons,specRead,
      supplyRead,recipient] at * <;> omega

/-- A structural round trip rejects missing, duplicate, reordered or
    unrelated entries. It does not authenticate a supplied value. -/
theorem canonical (s : Snapshot) :
    take es (restore s) = s ↔ ∃ source, take es source = s := by
  constructor
  · intro eq
    exact ⟨restore s,eq⟩
  · rintro ⟨source,rfl⟩
    exact roundtrip es source

/-- On failure the replay error is identical. On success, all readings
    needed by the event list still agree. -/
theorem replay :
    NativeEffectPrivacy.Result es (Iroha.replay es l)
      (Iroha.replay es (restore (take es l))) := by
  exact NativeEffectPrivacy.outcomes (agree es l) es fun _ mem => mem

theorem check (rows : List NativeEffects.Segment) (expected : List LedgerEvent)
    (limits : AssetKey → Nat) :
    NativeEffectCheck.check (restore (take (NativeEffects.trace rows) l)) rows expected limits =
      NativeEffectCheck.check l rows expected limits := by
  exact (NativeEffectPrivacy.independent rows expected (agree _ l) (fun _ _ => rfl)).symm

end SoraSwap.NativeReadSet

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeReadSet.exact_select, `SoraSwap.NativeReadSet.lookup,
      `SoraSwap.NativeReadSet.select_iff, `SoraSwap.NativeReadSet.support, `SoraSwap.NativeReadSet.outside,
      `SoraSwap.NativeReadSet.agree, `SoraSwap.NativeReadSet.iff, `SoraSwap.NativeReadSet.roundtrip,
      `SoraSwap.NativeReadSet.size, `SoraSwap.NativeReadSet.canonical, `SoraSwap.NativeReadSet.replay,
      `SoraSwap.NativeReadSet.check] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked finite ledger snapshot support, agreement, replay and offline effect decisions"
