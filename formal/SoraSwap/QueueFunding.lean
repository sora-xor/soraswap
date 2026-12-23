/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueBacking
import SoraSwap.QueueVisibility

/-! Optional offline test for the combined physical bound. Apply it in
addition to ordinary queue admission against the same snapshot. Only
direct keys add to the physical requirement at reservation time. -/
namespace SoraSwap.QueueFunding

open SigningFiles (Bytes)
open QueueRows (Resource keys cost ids)
open QueueStore (Store Quote Valid reserve accepts)
open QueueAuthority (key)
open QueueBacking (Covers required)
open QueueVisibility (entries Related)
open FeeFunding (Reserve)
open FeeLedger (Layout)

variable {n : Nat}

def free (l : Layout n) (ps : List Bytes) (s : Store) (b : SponsorPayment.Store n)
    (r : Reserve n) (a : Bytes) (i : Fin n) :=
  b.ledger.balance (l.index a) i - (required l ps s b a i + r a i)

def within (cash : Reserve n) (q : Quote) : Resource → Bool
  | .authority a j =>
    if h : j < n then decide (cost q.charges (.authority a j) ≤ cash a ⟨j,h⟩) else false
  | _ => true

def screen (cash : Reserve n) (q : Quote) := (keys q.charges).all (within cash q)

def inRange (n : Nat) (q : Quote) :=
  ∀ a j, Resource.authority a j ∈ keys q.charges → j < n

def approve (s : Store) (j : Nat) (q : Quote) (cash : Reserve n) :=
  accepts s j q && screen cash q

variable {l : Layout n} {ps : List Bytes} {s t : Store} {b : SponsorPayment.Store n}
  {r u : Reserve n} {q z : Quote} {j : Nat}

theorem account (layout : Layout n) (ledger : Ledger.State n) (reserved : Reserve n)
    (bill : FeeLimits.Bill) : inRange n (QueueAuthority.account layout ledger reserved bill) := by
  intro a j mem
  obtain ⟨x,_,eq⟩ := QueueAuthority.only _ mem
  simp [key] at eq
  rw [eq.2]
  exact Fin.isLt _

theorem sponsor (terms : SponsorCapacity.Terms) (req : SponsorPolicy.Request)
    (book : SponsorCapacity.Book) (bill : FeeLimits.Bill) :
    screen r (QueueSponsor.direct terms req book bill) = true := by
  apply List.all_eq_true.mpr
  intro k mem
  obtain ⟨_,_,_,_,kind⟩ := QueueSponsor.only mem
  rcases kind with rfl | ⟨_,_,rfl⟩ <;> rfl

theorem amounts :
    screen r q = true ↔ inRange n q ∧ ∀ a i, cost q.charges (key a i) ≤ r a i := by
  rw [screen,List.all_eq_true]
  constructor
  · intro all
    constructor
    · intro a j mem
      have ok := all _ mem
      apply Classical.byContradiction
      intro bad
      simp [within,bad] at ok
    · intro a i
      by_cases mem : key a i ∈ keys q.charges
      · simpa [key,within] using all _ mem
      · rw [QueueRows.absent mem]
        exact Nat.zero_le _
  · rintro ⟨valid,checks⟩ k mem
    cases k with
    | authority a j =>
      have good := valid a j mem
      simpa [key,within,good] using checks a ⟨j,good⟩
    | _ => rfl

theorem exact (valid : Valid s) (prior : Covers l ps s b r) (queued : reserve s j q = some t) :
    screen (free l ps s b r) q = true ↔ inRange n q ∧ Covers l ps t b r := by
  rw [amounts]
  apply and_congr_right
  intro _
  unfold Covers
  apply forall_congr'
  intro a
  apply forall_congr'
  intro i
  have enough := prior a i
  rw [free,required,required,(QueueStore.accounted valid queued (key a i)).1]
  unfold required at enough
  omega

theorem admission (valid : Valid s) (prior : Covers l ps s b r) :
    approve s j q (free l ps s b r) = true ↔
      ∃ t, reserve s j q = some t ∧ inRange n q ∧ Covers l ps t b r := by
  rw [approve,Bool.and_eq_true]
  constructor
  · rintro ⟨ok,pass⟩
    have eq : reserve s j q = some (QueueStore.insert s j q.charges) := by simp [reserve,ok]
    exact ⟨_,eq,(exact valid prior eq).mp pass⟩
  · rintro ⟨t,eq,after⟩
    exact ⟨(QueueStore.verdict valid).mpr ((QueueStore.exact valid).mp eq).1,
      (exact valid prior eq).mpr after⟩

theorem private_inputs (left : Valid s) (right : Valid t)
    (identity : j ∈ ids s.live ↔ j ∈ ids t.live)
    (holds : ∀ k ∈ keys q.charges, (entries s.live k).Perm (entries t.live k))
    (limits : Related q z)
    (cash : ∀ a i, key a i ∈ keys q.charges → r a i = u a i) :
    approve s j q r = approve t j z u := by
  rw [approve,approve,QueueVisibility.verdict left right identity holds limits]
  have eq : screen r q = screen u z := by
    apply Bool.eq_iff_iff.mpr
    rw [amounts,amounts,inRange,inRange,← limits.1]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro a
    apply forall_congr'
    intro i
    by_cases mem : key a i ∈ keys q.charges
    · rw [cash a i mem]
    · simp [QueueRows.absent mem]
  rw [eq]

end SoraSwap.QueueFunding
