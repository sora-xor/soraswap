/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedSafety

/-!
Protect credentials across the complete event history, including
nonpaying profiles. The monitor uses public verification keys and
password identifiers. The ideal observer can combine knowledge from
all profiles sharing a secret. Password identities are a separate
namespace. The monitor relies on an authentic, complete exposure log.
-/
namespace SoraSwap.CredentialGuard

open SigningBoundary (Seed)
open SignerTimeline (Population Event)
open SignerIsolation (Item)
open SharedObserver (Before Same Pooled)

structure Policy where
  keys : Seed → Bool
  passwords : Nat → Bool

def allUsers : Policy := ⟨fun _ => true,fun _ => true⟩

variable {p : Population} {policy : Policy} {xs ys : List (Event p)}

def clear (policy : Policy) : Event p → Bool
  | .exposeKey j => !(policy.keys (p.verification j))
  | .exposePassword id => !(policy.passwords id)
  | .send .. | .detached .. => true

def passed (policy : Policy) (xs : List (Event p)) := xs.all (clear policy)

def Secure (policy : Policy) (xs : List (Event p)) : Prop :=
  (∀ i k, policy.keys (p.verification k) = true →
    ¬ Before xs i (.key k) ∧ ¬ ∀ m, Before xs i (.signature k m)) ∧
  ∀ i id, policy.passwords id = true → ¬ Before xs i (.password id)

theorem append (policy : Policy) (xs ys : List (Event p)) :
    passed policy (xs ++ ys) = (passed policy xs && passed policy ys) := by
  exact List.all_append

theorem prefix_ok (ok : passed policy xs = true) (i : Nat) :
    passed policy (xs.take i) = true := by
  exact List.all_eq_true.mpr fun _ h =>
    List.all_eq_true.mp ok _ (List.mem_of_mem_take h)

theorem stopped (bad : passed policy xs = false) :
    passed policy (xs ++ ys) = false := by
  rw [append,bad,Bool.false_and]

theorem refused_iff :
    passed policy xs = false ↔
      (∃ j, Event.exposeKey j ∈ xs ∧ policy.keys (p.verification j) = true) ∨
      (∃ id, Event.exposePassword id ∈ xs ∧ policy.passwords id = true) := by
  rw [passed,List.all_eq_false]
  constructor
  · rintro ⟨e,mem,h⟩
    cases e with
    | send | detached => contradiction
    | exposeKey j => exact .inl ⟨j,mem,by simpa [clear] using h⟩
    | exposePassword id => exact .inr ⟨id,mem,by simpa [clear] using h⟩
  · rintro (⟨j,mem,h⟩ | ⟨id,mem,h⟩)
    · exact ⟨_,mem,by simp [clear,h]⟩
    · exact ⟨_,mem,by simp [clear,h]⟩

/-- No directory premise is needed to characterize the ideal observer. -/
theorem secure_iff :
    Secure policy xs ↔
      (∀ k, policy.keys (p.verification k) = true →
        ∀ j, Same p k j → Event.exposeKey j ∉ xs) ∧
      ∀ id, policy.passwords id = true → Event.exposePassword id ∉ xs := by
  constructor
  · intro h
    constructor
    · intro k chosen j same leak
      exact (h.1 xs.length k chosen).1 (SharedObserver.key.mpr ⟨j,same,by rwa [List.take_length]⟩)
    · intro id chosen leak
      exact h.2 xs.length id chosen (SharedObserver.password.mpr (by rwa [List.take_length]))
  · rintro ⟨keys,passwords⟩
    constructor
    · intro i k chosen
      rw [SharedObserver.key,SharedObserver.arbitrary]
      have privateKey : ¬ ∃ j, Same p k j ∧ Event.exposeKey j ∈ xs.take i := by
        rintro ⟨j,same,leak⟩
        exact keys k chosen j same (List.mem_of_mem_take leak)
      exact ⟨privateKey,privateKey⟩
    · intro i id chosen seen
      exact passwords id chosen (List.mem_of_mem_take (SharedObserver.password.mp seen))

theorem passed_of_secure (h : Secure policy xs) : passed policy xs = true := by
  cases failed : passed policy xs
  · exfalso
    obtain ⟨keys,passwords⟩ := secure_iff.mp h
    rcases refused_iff.mp failed with ⟨j,leak,chosen⟩ | ⟨id,leak,chosen⟩
    · exact keys j chosen j rfl leak
    · exact passwords id chosen leak
  · rfl

theorem secure_prefix (h : Secure policy xs) (i : Nat) : Secure policy (xs.take i) := by
  obtain ⟨keys,passwords⟩ := secure_iff.mp h
  exact secure_iff.mpr ⟨fun k h j same mem => keys k h j same (List.mem_of_mem_take mem),
    fun id h mem => passwords id h (List.mem_of_mem_take mem)⟩

/-- Only the choice of profiles at actual exposure events has to be closed
    under aliasing. The monitor never reads secret values. -/
def Closed (policy : Policy) (xs : List (Event p)) : Prop :=
  ∀ k j, Same p k j → Event.exposeKey j ∈ xs →
    policy.keys (p.verification k) = true → policy.keys (p.verification j) = true

theorem closed_iff (aliases : Closed policy xs) :
    passed policy xs = true ↔ Secure policy xs := by
  refine ⟨?_,passed_of_secure⟩
  intro ok
  have no : passed policy xs ≠ false := by rw [ok]; decide
  exact secure_iff.mpr ⟨fun k chosen j same leak => no (refused_iff.mpr
    (.inl ⟨j,leak,aliases k j same leak chosen⟩)),
    fun id chosen leak => no (refused_iff.mpr (.inr ⟨id,leak,chosen⟩))⟩

theorem passed_iff (directory : SharedSafety.Consistent p) :
    passed policy xs = true ↔ Secure policy xs := by
  exact closed_iff fun k j same _ selected => by rw [← directory k j same]; exact selected

theorem all_iff :
    passed allUsers xs = true ↔ Secure allUsers xs := by
  exact closed_iff fun _ _ _ _ _ => rfl

theorem gap (ok : passed policy xs = true) (failed : ¬ Secure policy xs) :
    ∃ k j, Same p k j ∧ Event.exposeKey j ∈ xs ∧ policy.keys (p.verification k) = true ∧
      policy.keys (p.verification j) = false := by
  have h : ¬ Closed policy xs := fun closed => failed ((closed_iff closed).mp ok)
  apply Classical.byContradiction
  intro none
  apply h
  intro k j same exposed chosen
  cases value : policy.keys (p.verification j) with
  | true => rfl
  | false => exact (none ⟨k,j,same,exposed,chosen,value⟩).elim

/-- A signature is a release, not the signing credential itself.
    This predicate follows only the constructors of the ideal term
    algebra. It makes no classification of arbitrary public bytes. -/
def Contains (p : Population) (policy : Policy) : Item → Prop
  | .key k => policy.keys (p.verification k) = true
  | .password id => policy.passwords id = true
  | .pair a b => Contains p policy a ∨ Contains p policy b
  | .data _ | .signature _ _ => False

theorem hidden (h : Secure policy xs) (i : Nat) {a : Item} (part : Contains p policy a) :
    ¬ Before xs i a := by
  induction a with
  | key k => exact (h.1 i k part).1
  | password id => exact h.2 i id part
  | signature | data => contradiction
  | pair a b left right =>
    intro seen
    rcases part with ha | hb
    · exact left ha (Pooled.left seen)
    · exact right hb (Pooled.right seen)

theorem hidden_iff :
    Secure policy xs ↔ ∀ i a, Contains p policy a → ¬ Before xs i a := by
  refine ⟨fun h i _ => hidden h i,?_⟩
  intro no
  refine ⟨fun i k chosen => ⟨no i (.key k) chosen,?_⟩,fun i id chosen => no i (.password id) chosen⟩
  rw [SharedObserver.arbitrary,← SharedObserver.key]
  exact no i (.key k) chosen

theorem pooled_iff :
    Secure policy xs ↔ ∀ a, Contains p policy a → ¬ Pooled xs a := by
  constructor
  · intro h a part
    have absent := hidden h xs.length part
    rwa [Before,List.take_length] at absent
  · intro no
    refine hidden_iff.mpr fun i a part seen => no a part ?_
    have final := SharedObserver.monotone (Nat.le_max_left i xs.length) a seen
    rwa [Before,List.take_of_length_le (Nat.le_max_right i xs.length)] at final

theorem secure_append :
    Secure policy (xs ++ ys) ↔ Secure policy xs ∧ Secure policy ys := by
  simp only [secure_iff,List.mem_append,not_or]
  grind

/-- Even when processing the whole history in one batch, the first
    failure has an exact event position. Index i counts events already
    processed, so the first bad prefix has length left.length + 1. -/
theorem first (failed : passed policy xs = false) :
    ∃ left e right, xs = left ++ e :: right ∧ clear policy e = false ∧
      ∀ i, passed policy (xs.take i) = true ↔ i ≤ left.length := by
  induction xs with
  | nil => cases failed
  | cons e rest ih =>
    cases h : clear policy e with
    | false =>
      refine ⟨[],e,rest,rfl,h,?_⟩
      intro i
      cases i with
      | zero => exact iff_of_true rfl (Nat.le_refl _)
      | succ i => simp [passed,h]
    | true =>
      have fail : passed policy rest = false := by
        simpa only [passed,List.all_cons,h,Bool.true_and] using failed
      obtain ⟨left,a,right,eq,hit,cut⟩ := ih fail
      refine ⟨e :: left,a,right,by rw [List.cons_append,eq],hit,?_⟩
      intro i
      cases i with
      | zero => exact iff_of_true rfl (Nat.zero_le _)
      | succ i =>
        simpa only [passed,List.take_succ_cons,List.all_cons,h,Bool.true_and,
          List.length_cons,Nat.succ_le_succ_iff] using cut i

theorem threshold (closed : Closed policy xs) (failed : passed policy xs = false) :
    ∃ left e right, xs = left ++ e :: right ∧ clear policy e = false ∧
      ∀ i, (∀ a, Contains p policy a → ¬ Before xs i a) ↔ i ≤ left.length := by
  obtain ⟨left,e,right,eq,hit,cut⟩ := first failed
  refine ⟨left,e,right,eq,hit,?_⟩
  intro i
  have prior : Closed policy (xs.take i) :=
    fun k j same h => closed k j same (List.mem_of_mem_take h)
  exact (pooled_iff (xs := xs.take i)).symm.trans ((closed_iff prior).symm.trans (cut i))

theorem password_only (p : Population) (id : Nat) :
    let xs : List (Event p) := [.exposePassword id]
    passed ⟨fun _ => true,fun _ => false⟩ xs = true ∧
    passed allUsers xs = false ∧
    ¬ Before xs 0 (.password id) ∧ Before xs 1 (.password id) := by
  dsimp only
  exact ⟨rfl,rfl,(fun leak => nomatch SharedObserver.password.mp leak),
    SharedObserver.password.mpr List.mem_cons_self⟩

end SoraSwap.CredentialGuard
