import Std

/-!
Settlement arithmetic of batch_amm/epoch_auction.ko. The book is the immutable
ordered list of crossing, non-cancelled capacities on one side at the chosen
tick. Base and quote are measured in their respective indivisible units.
Use lot = 1 for the contract's zero sentinel. The price ratio includes both
asset scales and the factor of one million in tick_price. The host is assumed
to implement exact floor division without intermediate overflow.
-/
namespace SoraSwap.Auction

structure Market where
  lot : Nat
  num : Nat
  den : Nat
  positive : 0 < lot ∧ 0 < num ∧ 0 < den

variable (s : Market)

def baseAt (matched total prior : Nat) :=
  (prior * matched / total) / s.lot * s.lot

def quoteAt (matched total prior : Nat) :=
  baseAt s matched total prior * s.num / s.den

/-- Difference of two rounded cumulative allocations. -/
def fills (f : Nat → Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | prior, cap :: rest => (f (prior + cap) - f prior) :: fills f (prior + cap) rest

private theorem telescope (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j)
    (caps : List Nat) (prior : Nat) :
    (fills f prior caps).sum + f prior = f (prior + caps.sum) := by
  induction caps generalizing prior with
  | nil => simp [fills]
  | cons cap rest ih =>
    rw [fills, List.sum_cons, List.sum_cons, ← Nat.add_assoc, ← ih (prior + cap)]
    have h := mono prior (prior + cap) (Nat.le_add_right _ _)
    omega

private theorem increasing (m total i j : Nat) (h : i ≤ j) :
    baseAt s m total i ≤ baseAt s m total j :=
  Nat.mul_le_mul_right _ (Nat.div_le_div_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)))

theorem side_totals (caps : List Nat) (m : Nat) (matched : m ≤ caps.sum)
    (whole : s.lot ∣ m) :
    (fills (baseAt s m caps.sum) 0 caps).sum = m ∧
    (fills (quoteAt s m caps.sum) 0 caps).sum = m * s.num / s.den := by
  have last : baseAt s m caps.sum caps.sum = m := by
    by_cases h : 0 < caps.sum
    · unfold baseAt
      rw [Nat.mul_div_cancel_left _ h, Nat.div_mul_cancel whole]
    · have z : m = 0 := by omega
      simp [z, baseAt]
  have first : baseAt s m caps.sum 0 = 0 := by simp [baseAt]
  have a := telescope _ (increasing s m caps.sum) caps 0
  have b := telescope (quoteAt s m caps.sum) (fun i j hij =>
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (increasing s m caps.sum i j hij))) caps 0
  simp only [quoteAt, first, Nat.zero_add, Nat.add_zero, Nat.zero_mul, Nat.zero_div, last] at a b
  exact ⟨a, b⟩

/-- Both sides settle exactly the same base and quote even with different
    numbers of orders. Fractional remainders are shared through the prefixes. -/
theorem clearing (bids asks : List Nat) (hb : s.lot ∣ bids.sum) (ha : s.lot ∣ asks.sum) :
    let m := min bids.sum asks.sum
    (fills (baseAt s m bids.sum) 0 bids).sum = (fills (baseAt s m asks.sum) 0 asks).sum ∧
    (fills (quoteAt s m bids.sum) 0 bids).sum = (fills (quoteAt s m asks.sum) 0 asks).sum := by
  have hm : s.lot ∣ min bids.sum asks.sum := by
    rcases Nat.le_total bids.sum asks.sum with h | h
    · rwa [Nat.min_eq_left h]
    · rwa [Nat.min_eq_right h]
  have b := side_totals s bids _ (Nat.min_le_left _ _) hm
  have a := side_totals s asks _ (Nat.min_le_right _ _) hm
  exact ⟨b.1.trans a.1.symm, b.2.trans a.2.symm⟩

private theorem difference {x y k d : Nat} (hd : 0 < d) (bound : y ≤ x + k * d) :
    y / d ≤ x / d + k := by
  have h := Nat.div_le_div_right (c := d) bound
  rwa [Nat.add_mul_div_right _ _ hd] at h

theorem order_bounds (m total prior cap : Nat) (positive : 0 < total)
    (matched : m ≤ total) (lots : s.lot ∣ cap) :
    baseAt s m total (prior + cap) ≤ baseAt s m total prior + cap := by
  have h : (prior + cap) * m / total ≤ prior * m / total + cap :=
    difference positive (by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ matched) _)
  have h' : (prior + cap) * m / total / s.lot ≤ prior * m / total / s.lot + cap / s.lot :=
    difference s.positive.1 (by rwa [Nat.div_mul_cancel lots])
  have scale := Nat.mul_le_mul_right s.lot h'
  rwa [Nat.add_mul _ (cap / s.lot) s.lot, Nat.div_mul_cancel lots] at scale

/-- A bid capacity rounded down to lots costs no more than the quote deposit.
    The analogous ask bound is immediate from order_bounds and cap ≤ deposit. -/
theorem bid_refund (m total prior cap deposit : Nat) (positive : 0 < total)
    (matched : m ≤ total) (lots : s.lot ∣ cap)
    (budget : cap ≤ deposit * s.den / s.num) :
    let cost := quoteAt s m total (prior + cap) - quoteAt s m total prior
    cost ≤ deposit ∧ deposit - cost + cost = deposit := by
  have h := Nat.mul_le_mul_right s.num (order_bounds s m total prior cap positive matched lots)
  rw [Nat.add_mul] at h
  have paid := (Nat.le_div_iff_mul_le s.positive.2.1).mp budget
  have inc : quoteAt s m total (prior + cap) ≤ quoteAt s m total prior + deposit :=
    difference s.positive.2.2 (by omega)
  dsimp only
  omega

end SoraSwap.Auction
