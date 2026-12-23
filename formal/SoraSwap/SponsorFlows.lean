/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorAdmission

/-! Program debits in execution order. Each singleton is authorized
again. The selected budget terms are fixed across the fee suffix. -/
namespace SoraSwap.SponsorFlows

open SigningFiles (Bytes)
open ManifestFees (Charge total Kind)
open SponsorPolicy (Request Policy resolve Approved)
open SponsorCapacity (Book Cell Budget Terms Window keys windows debit)
open FeeLimits (Bill charges allowed covers)

abbrev Decisions := Kind → Policy

def one (f : Decisions) (t : Terms) (q : Request) (s : Book) (x : Charge) :=
  if resolve (f x.kind) q && covers q.intent.limits x then debit t q s x else none

def run (f : Decisions) (t : Terms) (q : Request) (s : Book) : List Charge → Option Book
  | [] => some s
  | x :: xs => (one f t q s x).bind fun u => run f t q u xs

variable {t : Terms} {q : Request} {s u : Book} {x : Charge} {xs : List Charge}
    {f : Decisions} {id : Bytes} {b : Budget} {bill : Bill}

theorem singleton : one f t q s x = some u ↔
    Approved (f x.kind) q ∧ covers q.intent.limits x ∧ debit t q s x = some u := by
  simp [one,SponsorPolicy.exact,and_assoc]

theorem permission (ok : run f t q s xs = some u) :
    xs.all (covers q.intent.limits) = true ∧
    ∀ y ∈ xs, Approved (f y.kind) q := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨approved,limit,_⟩ := singleton.mp h
    obtain ⟨limits,auth⟩ := ih k
    exact ⟨by simp [limit,limits],List.forall_mem_cons.mpr ⟨approved,auth⟩⟩

theorem away (ok : run f t q s xs = some u) {p a : Bytes}
    (independent : p ≠ q.program ∨ ∀ y ∈ xs, y.asset ≠ a) : u p a = s p a := by
  induction xs generalizing s with
  | nil => cases ok; rfl
  | cons x xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih k (by grind)]
    exact SponsorCapacity.locality (singleton.mp h).2.2 _ _ (by grind)

theorem funds (ok : run f t q s xs = some u) (a : Bytes) :
    (u q.program a).vault + total a xs = (s q.program a).vault := by
  induction xs generalizing s with
  | nil => cases ok; simp [total]
  | cons x xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp ok
    have eq := ih k
    have step := (singleton.mp h).2.2
    rw [total]
    by_cases same : x.asset = a
    · subst a
      obtain ⟨_,entry⟩ := SponsorCapacity.charged.mp step
      have debit := (SponsorCapacity.effect entry).1
      simp only [ite_true]; omega
    · rw [SponsorCapacity.locality step q.program a (.inr (Ne.symm same))] at eq
      simpa [same] using eq

theorem counters (ok : run f t q s xs = some u) (budget : t.lookup q.program q.revision id = some b)
    (w : Window) :
    (u q.program id).spent w = (s q.program id).spent w +
      (if w ∈ keys q b then total id xs else 0) := by
  induction xs generalizing s with
  | nil => cases ok; simp [total]
  | cons x xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp ok
    rw [ih k,total]
    have step := (singleton.mp h).2.2
    by_cases same : x.asset = id
    · subst id
      obtain ⟨budget',entry⟩ := SponsorCapacity.charged.mp step
      have eq := Option.some.inj (budget.symm.trans entry.budget)
      subst budget'
      rw [entry.changed]
      simp only [SponsorCapacity.write,SponsorCapacity.increment,and_self,ite_true]
      split <;> omega
    · rw [SponsorCapacity.locality step q.program id (.inr (Ne.symm same))]
      simp [same]

theorem last (ok : run f t q s xs = some u) (used : ∃ y ∈ xs, y.asset = id) :
    t.globalAsset id ∧ ∃ budget, t.lookup q.program q.revision id = some budget ∧
      budget.reserve ≤ (u q.program id).vault ∧
      ∀ w k, (w,k) ∈ windows q budget → (u q.program id).spent w ≤ k := by
  induction xs generalizing s with
  | nil => simp at used
  | cons x xs ih =>
    obtain ⟨v,h,k⟩ := Option.bind_eq_some_iff.mp ok
    by_cases later : ∃ y ∈ xs, y.asset = id
    · exact ih k later
    have same : x.asset = id := by grind
    subst id
    rw [away k (.inr (by grind))]
    obtain ⟨b,entry⟩ := SponsorCapacity.charged.mp (singleton.mp h).2.2
    have effect := SponsorCapacity.effect entry
    exact ⟨entry.globalAsset,b,entry.budget,effect.2.1,
      fun w n key => (effect.2.2.2.1 w n key).2.1⟩

theorem bounded (ok : run f t q s (charges bill) = some u)
    (canon : ManifestFees.Canonical q.intent.limits) (a : Bytes) :
    (u q.program a).vault + total a (charges bill) = (s q.program a).vault ∧
    total a (charges bill) ≤ total a q.intent.limits ∧
    (0 < total a (charges bill) → ∃ b, t.lookup q.program q.revision a = some b ∧
      b.reserve ≤ (u q.program a).vault ∧
      ∀ w k, (w,k) ∈ windows q b →
        (u q.program a).spent w = (s q.program a).spent w + total a (charges bill) ∧
        (u q.program a).spent w ≤ k) := by
  refine ⟨funds ok a,FeeLimits.bounded canon (permission ok).1 a,?_⟩
  intro pos
  obtain ⟨_,b,eq,reserve,limit⟩ := last ok (SponsorAdmission.positive pos)
  refine ⟨b,eq,reserve,?_⟩
  intro w k mem
  exact ⟨by rw [counters ok eq,ite_eq_left ((SponsorCapacity.membership q b w).mpr ⟨k,mem⟩)],
    limit w k mem⟩

end SoraSwap.SponsorFlows
