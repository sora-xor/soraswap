/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TickPublic

/-!
A tick changes the output credited to an order without changing its owner
or marking it claimed. Account for those unclaimed units by owner and side.
The totals here are book entries. Withdrawing assets is a separate operation.
-/
namespace SoraSwap.TickPublic

variable {n m : Nat} {s t : View n m}

def View.unclaimed (s : View n m) (k : Fin m) := s.output k - s.claimed k

def View.belongs (s : View n m) (person : Fin n) (side : Int) (k : Fin m) : Bool :=
  decide (s.owner k = some person ∧ s.side k = side)

def View.credit (s : View n m) (person : Fin n) (side : Int) :=
  total fun k => if s.belongs person side k then s.unclaimed k else 0

def added (s t : View n m) (person : Fin n) (side : Int) :=
  total fun k => if s.belongs person side k then t.output k - s.output k else 0

theorem Order.credit {k : Fin m} (h : Order s t k) :
    t.unclaimed k - s.unclaimed k = t.output k - s.output k ∧
    (s.unclaimed k < t.unclaimed k ↔ t.remaining k < s.remaining k) ∧
    (s.claimed k ≤ s.output k → t.claimed k ≤ t.output k) ∧
    (s.remaining k + s.input k = s.placed k →
      t.remaining k + t.input k = t.placed k) := by
  obtain ⟨⟨_,_,_,placed,claimed⟩,forward,principal,exchange,_⟩ := h
  unfold View.unclaimed
  omega

theorem History.credit (h : History s t) (person : Fin n) (side : Int) :
    t.credit person side = s.credit person side + added s t person side ∧
    0 ≤ added s t person side ∧ added s t person side ≤ gained s t := by
  let belongs := s.belongs person side
  let f := fun k => if belongs k then s.unclaimed k else 0
  let g := fun k => if t.belongs person side k then t.unclaimed k else 0
  let w := fun k => if belongs k then t.output k - s.output k else 0
  have rows (k : Fin m) : g k - f k = w k ∧ 0 ≤ w k ∧ w k ≤ t.output k - s.output k := by
    have order := h.report.orders k
    have growth := order.credit.1
    have forward := order.forward.2
    have same : t.belongs person side k = belongs k := by
      simp [belongs, View.belongs, order.fixed.1,order.fixed.2.1]
    simp only [g,f,w,same]
    split <;> omega
  suffices ∀ ks : List (Fin m),
      (ks.map g).sum = (ks.map f).sum + (ks.map w).sum ∧
      0 ≤ (ks.map w).sum ∧ (ks.map w).sum ≤ (ks.map t.output).sum - (ks.map s.output).sum
      from this _
  intro ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have row := rows k
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Refunds can reduce remaining principal without a fill. This bound also
    covers closed orders left in the book. A deposit or withdrawal needs
    its own proof to explain the difference from the placed amount. -/
structure Accounted (s : View n m) : Prop where
  principal : ∀ k, s.remaining k + s.input k ≤ s.placed k
  started : ∀ k, 0 ≤ s.input k
  entitled : ∀ k, s.claimed k ≤ s.output k
  owned : ∀ k, 0 < s.placed k → ∃ person, s.owner k = some person

theorem History.accounted (h : History s t) (opening : Accounted s) : Accounted t :=
  { principal k := by
      rw [(h.report.orders k).principal, (h.report.orders k).fixed.2.2.2.1]
      exact opening.principal k
    started k := Int.le_trans (opening.started k) (h.report.orders k).forward.1
    entitled k := (h.report.orders k).credit.2.2.1 (opening.entitled k)
    owned k positive := by
      have fixed := (h.report.orders k).fixed
      rw [fixed.2.2.2.1] at positive
      rw [fixed.1]
      exact opening.owned k positive }

/-- Only the final typed remaining quantity is needed to bound *all*
    prior executions in this interval by the original placed amount. -/
theorem History.no_overfill {u : View n m} (before : History s t) (after : History t u)
    (opening : Accounted s) (remaining : ∀ k, 0 ≤ u.remaining k) (k : Fin m) :
    0 ≤ t.remaining k ∧ t.input k ≤ s.placed k := by
  have frame := (before.report.orders k).principal
  have principal := opening.principal k
  have next := after.report.orders k
  have monotone := next.forward.1
  have preserved := next.principal
  have valid := remaining k
  omega

/-- Any difference between placed and still accounted input is constant
    through a tick interval. A closed order cannot trade in that interval. -/
theorem History.retired (h : History s t) (k : Fin m) (empty : s.remaining k = 0)
    (valid : 0 ≤ t.remaining k) :
    t.remaining k = 0 ∧ t.input k = s.input k ∧ t.output k = s.output k ∧
    t.claimed k = s.claimed k ∧ t.placed k - t.input k = s.placed k - s.input k := by
  obtain ⟨⟨_,_,_,placed,claimed⟩,forward,principal,exchange,_⟩ := h.report.orders k
  omega

private theorem total_pos (f : Fin m → Int) (each : ∀ k, 0 ≤ f k) (k : Fin m)
    (pos : 0 < f k) : 0 < total f := by
  suffices ∀ ks : List (Fin m), 0 ≤ (ks.map f).sum ∧ (k ∈ ks → 0 < (ks.map f).sum)
    from (this _).2 (List.mem_finRange k)
  intro ks
  induction ks with
  | nil => simp
  | cons i ks ih =>
    simp only [List.mem_cons,List.map_cons,List.sum_cons]
    have item := each i
    refine ⟨by omega, ?_⟩
    rintro (rfl | mem)
    · omega
    · have inside := ih.2 mem
      omega

/-- A changed balance implies a real beneficiary in an accounted book.
    No assertion equates the observed balance row to the beneficiary. -/
theorem History.beneficiary (h : History s t) (opening : Accounted s)
    (remaining : ∀ k, 0 ≤ t.remaining k) (coin : Ledger.Asset) (who : Fin n)
    (move : t.balance coin who ≠ s.balance coin who) :
    ∃ k person, s.owner k = some person ∧ t.owner k = some person ∧
      s.input k < t.input k ∧ t.input k ≤ s.placed k ∧
      s.unclaimed k < t.unclaimed k ∧
      s.credit person (s.side k) < t.credit person (s.side k) ∧
      (t.remaining k = 0 → s.minimum k ≤ t.output k) := by
  obtain ⟨k,consumed,increased,paid,fixed,final⟩ := h.origin coin who move
  have bound := (h.no_overfill .stay opening remaining k).2
  have start := opening.started k
  obtain ⟨person,owner⟩ := opening.owned k (by omega)
  refine ⟨k,person,owner,fixed.trans owner,increased,bound,
    (h.report.orders k).credit.2.1.mpr consumed,?_,final⟩
  rw [(h.credit person (s.side k)).1]
  have pos : 0 < added s t person (s.side k) := by
    apply total_pos _ _ k
    · simp [View.belongs,owner]
      omega
    · intro i
      have a := (h.report.orders i).forward.2
      split <;> omega
  omega

end SoraSwap.TickPublic
