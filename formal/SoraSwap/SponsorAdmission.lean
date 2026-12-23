/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorCapacity
import SoraSwap.FeeDraft

/-! Admission groups both quoted components by definition. Settlement
rechecks the signed limits on singletons in the reverse order. Relating
the combined amount to the transaction budget needs coverage by the
admitted quote with the same budget terms. -/
namespace SoraSwap.SponsorAdmission

open SigningFiles (Bytes)
open SponsorPolicy (Request Policy resolve Approved)
open SponsorCapacity (Terms Book Capacity check)
open FeeLimits (Bill charges allowed)
open FeeDraft (components)
open ManifestFees (Charge total)
open FeeDecimal (fits Fits)

def groups (t : Terms) (q : Request) (s : Book) (xs : List Charge) :=
  xs.all fun x => fits x.amount && check t q s x.asset (total x.asset xs)

def accepts (p : Policy) (t : Terms) (q : Request) (s : Book) (b : Bill) :=
  resolve p q && allowed q.intent.limits b && groups t q s (components b)

def covered (quote actual : Bill) := allowed (components quote) actual

variable {t : Terms} {p : Policy} {q : Request} {s : Book} {b live : Bill}

theorem totals (b : Bill) (a : Bytes) :
    total a (components b) = total a (charges b) := by
  unfold components charges FeeLimits.row
  split <;> split <;> simp [total,Nat.add_comm]

theorem positive {xs : List Charge} {a : Bytes} (used : 0 < total a xs) :
    ∃ x ∈ xs, x.asset = a := by
  induction xs with
  | nil => simp [total] at used
  | cons x xs ih =>
    by_cases same : x.asset = a
    · exact ⟨x,List.mem_cons_self,same⟩
    have pos : 0 < total a xs := by simpa [total,same] using used
    obtain ⟨y,h,k⟩ := ih pos
    exact ⟨y,List.mem_cons_of_mem _ h,k⟩

theorem exact : accepts p t q s b = true ↔
    Approved p q ∧ allowed q.intent.limits b ∧
    ∀ x ∈ components b, Fits x.amount ∧ t.globalAsset x.asset ∧
      ∃ budget, t.lookup q.program q.revision x.asset = some budget ∧
        Capacity q budget (s q.program x.asset) (total x.asset (charges b)) := by
  simp [accepts,groups,List.all_eq_true,SponsorPolicy.exact,SponsorCapacity.approved,
    FeeDecimal.fits_iff,totals,and_assoc]

theorem dominated (ok : covered b live) (a : Bytes) :
    total a (charges live) ≤ total a (charges b) := by
  rw [← totals b]
  exact FeeLimits.bounded (FeeDraft.ordered b) ok a

theorem ceiling (ok : accepts p t q s b) (bound : covered b live) (a : Bytes)
    (used : 0 < total a (charges live)) :
    t.globalAsset a ∧ ∃ budget, t.lookup q.program q.revision a = some budget ∧
      total a (charges live) ≤ budget.transaction ∧
      total a (charges live) + budget.reserve ≤ (s q.program a).vault ∧
      ∀ w k, (w,k) ∈ SponsorCapacity.windows q budget →
        (s q.program a).spent w + total a (charges live) ≤ k := by
  have le := dominated bound a
  have h := Nat.lt_of_lt_of_le used le
  rw [← totals] at h
  obtain ⟨x,mem,rfl⟩ := positive h
  obtain ⟨_,scope,budget,found,_,cost,_,counters,_,vault⟩ := (exact.mp ok).2.2 x mem
  refine ⟨scope,budget,found,Nat.le_trans le cost,by omega,?_⟩
  intro w k key
  exact Nat.le_trans (Nat.add_le_add_left le _) (counters w k key).2

theorem signed (ok : accepts p t q s b) (bound : covered b live)
    (ordered : ManifestFees.Canonical q.intent.limits) (a : Bytes) :
    total a (charges live) ≤ total a q.intent.limits := by
  exact Nat.le_trans (dominated bound a) (FeeLimits.bounded ordered (exact.mp ok).2.1 a)

theorem strict (ok : accepts p t q s b) :
    q.intent.sponsor = some (q.program,q.revision) ∧ p.privateRoot = false ∧
    q.ops ≠ [] := by
  have h := (exact.mp ok).1
  obtain ⟨_,_,_,_,rules⟩ := h.selected
  exact ⟨h.signed,h.permitted,(SponsorPolicy.batch.mp rules).1⟩

end SoraSwap.SponsorAdmission
