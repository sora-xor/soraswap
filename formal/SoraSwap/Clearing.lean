import SoraSwap.Auction
import SoraSwap.Pricing

/-!
EpochAuction.compute_clearing over grid indices. Each index has its own
immutable crossing book and lot size. The winning indices need not be
contiguous. All capacities are expressed in whole base ticks.
-/
namespace SoraSwap.Clearing

structure Book where
  market : Auction.Market
  bids : List Nat
  asks : List Nat
  bidLots : market.lot ∣ bids.sum
  askLots : market.lot ∣ asks.sum

def volume (b : Book) := min b.bids.sum b.asks.sum
def gap (b : Book) := b.bids.sum - b.asks.sum + (b.asks.sum - b.bids.sum)

structure Best where
  lo : Nat
  hi : Nat
  amount : Nat
  imbalance : Nat

def Better (b : Book) (w : Best) : Prop :=
  volume b > w.amount ∨ (volume b = w.amount ∧ gap b < w.imbalance)

def Tie (b : Book) (w : Best) : Prop := volume b = w.amount ∧ gap b = w.imbalance

instance (b : Book) (w : Best) : Decidable (Better b w) := by unfold Better; infer_instance
instance (b : Book) (w : Best) : Decidable (Tie b w) := by unfold Tie; infer_instance

def update (w : Best) (b : Book) (i : Nat) : Best :=
  if Better b w then ⟨i, i, volume b, gap b⟩
  else if Tie b w then { w with hi := i } else w

def scan (atTick : Nat → Book) : Nat → Best
  | 0 => ⟨0,0,0,0⟩
  | n+1 => update (scan atTick n) (atTick n) n

structure Correct (f : Nat → Book) (n : Nat) (w : Best) : Prop where
  optimal : ∀ i < n, ¬Better (f i) w
  ends : 0 < w.amount → w.lo ≤ w.hi ∧ w.hi < n ∧ Tie (f w.lo) w ∧ Tie (f w.hi) w
  bounds : 0 < w.amount → ∀ i < n, Tie (f i) w → w.lo ≤ i ∧ i ≤ w.hi

theorem scan_correct (f : Nat → Book) (n : Nat) : Correct f n (scan f n) := by
  induction n with
  | zero => constructor <;> simp [scan]
  | succ n ih =>
    generalize eq : scan f n = w at ih
    rw [scan, eq, update]
    by_cases wins : Better (f n) w
    · rw [ite_eq_left wins]
      refine ⟨?_, by simp [Tie], ?_⟩
      · intro i hi
        by_cases last : i = n
        · simp [last, Better]
        have old := ih.optimal i (by omega)
        simp only [Better] at *
        omega
      · intro _ i hi tied
        by_cases last : i = n
        · simp [last]
        have old := ih.optimal i (by omega)
        simp only [Tie, Better] at *
        omega
    rw [ite_eq_right wins]
    by_cases tie : Tie (f n) w
    · rw [ite_eq_left tie]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi
        by_cases last : i = n
        · subst i; exact wins
        · exact ih.optimal i (by omega)
      · intro pos
        obtain ⟨left, right, first, _⟩ := ih.ends pos
        exact ⟨by simp only; omega, by simp, first, tie⟩
      · intro pos i hi matchScore
        obtain ⟨left, right, _, _⟩ := ih.ends pos
        by_cases last : i = n
        · simp only; omega
        have := ih.bounds pos i (by omega) matchScore
        simp only
        omega
    rw [ite_eq_right tie]
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      by_cases last : i = n
      · subst i; exact wins
      · exact ih.optimal i (by omega)
    · intro pos
      obtain ⟨left, right, first, last⟩ := ih.ends pos
      exact ⟨left, by omega, first, last⟩
    · intro pos i hi tied
      have ne : i ≠ n := fun eq => tie (eq ▸ tied)
      exact ih.bounds pos i (by omega) tied

def middle (w : Best) := w.lo + (w.hi - w.lo) / 2

def choose (f : Nat → Book) (n : Nat) : Option Nat :=
  let w := scan f n
  if w.amount = 0 then none
  else if 0 < (w.hi - w.lo) / 2 ∧ Tie (f (middle w)) w then some (middle w)
  else some w.lo

theorem no_trade (f : Nat → Book) (n : Nat) :
    choose f n = none ↔ ∀ i < n, volume (f i) = 0 := by
  have h := scan_correct f n
  unfold choose
  generalize scan f n = w at *
  dsimp only
  by_cases empty : w.amount = 0
  · simp only [empty, ite_true, true_iff]
    intro i hi
    have := h.optimal i hi
    unfold Better at this
    omega
  · have pos : 0 < w.amount := by omega
    obtain ⟨_, valid, _, last⟩ := h.ends pos
    have active : volume (f w.hi) ≠ 0 := by rw [last.1]; omega
    have ne : ¬ ∀ i < n, volume (f i) = 0 := fun all => active (all _ valid)
    simp only [ite_eq_right empty, ne]
    split <;> simp

theorem winning {f : Nat → Book} {n i : Nat} (picked : choose f n = some i) :
    i < n ∧ 0 < volume (f i) ∧
    ∀ j < n, volume (f j) ≤ volume (f i) ∧
      (volume (f j) = volume (f i) → gap (f i) ≤ gap (f j)) := by
  have h := scan_correct f n
  unfold choose at picked
  generalize scan f n = w at *
  dsimp only at picked
  split at picked
  · contradiction
  rename_i active
  have pos : 0 < w.amount := by omega
  obtain ⟨left, right, lo, _⟩ := h.ends pos
  have chosen : i < n ∧ Tie (f i) w := by
    split at picked
    · rename_i good
      cases picked
      exact ⟨by unfold middle; omega, good.2⟩
    · cases picked
      exact ⟨by omega, lo⟩
  refine ⟨chosen.1, by rw [chosen.2.1]; omega, ?_⟩
  intro j hj
  have := h.optimal j hj
  rw [chosen.2.1, chosen.2.2]
  unfold Better at this
  omega

/-- The contract divides a tick distance by the grid spacing, then
by two. In indices this is precisely the lower midpoint. -/
def price (lower spacing i : Nat) := lower + i * spacing

theorem midpoint (lower spacing : Nat) (w : Best) (step : 0 < spacing) :
    price lower spacing w.lo +
      ((price lower spacing w.hi - price lower spacing w.lo) / spacing / 2) * spacing =
    price lower spacing (middle w) := by
  simp only [price, middle, Nat.add_mul, Nat.add_sub_add_left, ← Nat.sub_mul,
    Nat.mul_div_cancel _ step, Nat.add_assoc]

theorem grid (lower upper spacing : Nat) (step : 0 < spacing) (ordered : lower ≤ upper)
    (aligned : spacing ∣ upper - lower) (cap : (upper - lower) / spacing + 1 ≤ 64) :
    let n := (upper - lower) / spacing + 1
    n ≤ 64 ∧ price lower spacing (n - 1) = upper ∧
      ∀ i, i < n ↔ price lower spacing i ≤ upper := by
  refine ⟨cap, ?_, ?_⟩
  · simpa [price, Nat.div_mul_cancel aligned] using Nat.add_sub_of_le ordered
  · intro i
    simp only [price, Nat.lt_succ_iff, Nat.le_div_iff_mul_le step]
    omega

theorem balanced {f : Nat → Book} {n i : Nat} (picked : choose f n = some i) :
    let b := f i
    let m := volume b
    0 < m ∧
    (Auction.fills (Auction.baseAt b.market m b.bids.sum) 0 b.bids).sum = m ∧
    (Auction.fills (Auction.baseAt b.market m b.asks.sum) 0 b.asks).sum = m ∧
    (Auction.fills (Auction.quoteAt b.market m b.bids.sum) 0 b.bids).sum = m * b.market.num / b.market.den ∧
    (Auction.fills (Auction.quoteAt b.market m b.asks.sum) 0 b.asks).sum = m * b.market.num / b.market.den := by
  have lots : (f i).market.lot ∣ volume (f i) := by
    unfold volume
    rcases Nat.le_total (f i).bids.sum (f i).asks.sum with h | h
    · rw [Nat.min_eq_left h]; exact (f i).bidLots
    · rw [Nat.min_eq_right h]; exact (f i).askLots
  have bids := Auction.side_totals _ _ _ (Nat.min_le_left _ _) lots
  have asks := Auction.side_totals _ _ _ (Nat.min_le_right _ _) lots
  exact ⟨(winning picked).2.1, bids.1, asks.1, bids.2, asks.2⟩

/-- Lot size is the least positive base quantity worth at least one
quote tick. A nonzero base fill therefore always pays something, even
when calculated as the difference of two independently floored prefixes. -/
theorem lot_payment (s : Auction.Market) (lot : s.lot = Pricing.up s.den s.num)
    (matched total prior cap : Nat)
    (positive : Auction.baseAt s matched total prior < Auction.baseAt s matched total (prior + cap)) :
    Auction.quoteAt s matched total prior < Auction.quoteAt s matched total (prior + cap) := by
  let x := Auction.baseAt s matched total prior
  let y := Auction.baseAt s matched total (prior + cap)
  have enough : s.den ≤ s.lot * s.num :=
    (Pricing.ceil_iff _ _ _ s.positive.2.1).mp (Nat.le_of_eq lot.symm)
  have plus : x + s.lot ≤ y := by
    have order := Nat.lt_of_mul_lt_mul_right positive
    dsimp only [x, y, Auction.baseAt]
    simpa [Nat.add_mul] using Nat.mul_le_mul_right s.lot order
  have upper := Nat.mul_le_mul_right s.num plus
  rw [Nat.add_mul] at upper
  have bound : x * s.num + 1 * s.den ≤ y * s.num := by omega
  have := Nat.div_le_div_right (c := s.den) bound
  rwa [Nat.add_mul_div_right _ _ s.positive.2.2] at this

end SoraSwap.Clearing
