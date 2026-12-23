import SoraSwap.Pricing

/-!
N3X operations over the three basket legs, in units of 10⁻²⁸ per coin.
Each leg tracks only the vault balance attributable to this hub. The
balance equations assume admitted transfers and an isolated N3X mint.
N3xLedger sums matching legs when definitions coincide. The fee reserve
is excluded from backing.
-/
namespace SoraSwap.N3x
open Pricing

structure Leg where
  basket : Nat
  fees : Nat
  custody : Nat

def Covered (t : Nat) (l : Leg) : Prop :=
  l.custody = l.basket + l.fees ∧ t ∣ l.basket ∧ t ∣ l.fees

def fee (q rate t : Nat) := down (q * rate) 10000 t
def contribution (q rate t : Nat) := q - fee q rate t

def fund (l : Leg) (q rate t : Nat) : Leg :=
  ⟨l.basket + contribution q rate t, l.fees + fee q rate t, l.custody + q⟩

def gross (l : Leg) (burn supply t : Nat) := down (l.basket * burn) supply t
def release (l : Leg) (burn supply rate t : Nat) : Leg :=
  let amount := gross l burn supply t
  let charge := fee amount rate t
  ⟨l.basket - amount, l.fees + charge, l.custody - (amount - charge)⟩

def payFees (l : Leg) : Leg := ⟨l.basket, 0, l.custody - l.fees⟩

variable {q rate t burn supply : Nat} {l : Leg}

theorem fund_covered (h : Covered t l) (precision : t ∣ q) (tick : 0 < t) (bps : rate < 10000) :
    Covered t (fund l q rate t) := by
  obtain ⟨eq, db, df⟩ := h
  obtain ⟨_, split, feeTick, netTick⟩ := split_bps q rate t (by omega) tick precision
  exact ⟨by unfold fund contribution fee; dsimp only; omega, Nat.dvd_add db netTick,
    Nat.dvd_add df feeTick⟩

theorem release_covered (h : Covered t l) (tick : 0 < t) (bps : rate < 10000)
    (pos : 0 < supply) (le : burn ≤ supply) :
    Covered t (release l burn supply rate t) ∧
    (release l burn supply rate t).custody +
      contribution (gross l burn supply t) rate t = l.custody := by
  obtain ⟨eq, db, df⟩ := h
  have bounded := proportional_bound l.basket le pos tick
  have precise := (floor_spec (l.basket * burn) supply t pos tick).2.2
  obtain ⟨_, split, feeTick, _⟩ := split_bps _ rate t (by omega) tick precise
  refine ⟨⟨?_, Nat.dvd_sub db precise, Nat.dvd_add df feeTick⟩, ?_⟩ <;>
    simp only [release, contribution, gross, fee] <;> omega

theorem full_release (h : Covered t l) (pos : 0 < supply) :
    (release l supply supply rate t).basket = 0 := by
  have precise := h.2.1
  have eq : l.basket * supply / (t * supply) = l.basket / t := by
    rw [Nat.mul_comm l.basket, Nat.mul_comm t, Nat.mul_div_mul_left _ _ pos]
  simp [release, gross, down, eq, Nat.div_mul_cancel precise]

theorem fees_once (h : Covered t l) :
    Covered t (payFees l) ∧ (payFees l).custody + l.fees = l.custody ∧
    payFees (payFees l) = payFees l := by
  refine ⟨⟨?_, h.2.1, Nat.dvd_zero _⟩, ?_, by simp [payFees]⟩ <;> simp [payFees, h.1]

structure Ticks where
  a : Nat
  b : Nat
  c : Nat
  hub : Nat
  positive : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < hub

structure State where
  a : Leg
  b : Leg
  c : Leg
  total : Nat

def weight (s : State) := s.a.basket + s.b.basket + s.c.basket

def cap : Nat := 10^46 * 10^28

structure Valid (u : Ticks) (s : State) : Prop where
  a : Covered u.a s.a
  b : Covered u.b s.b
  c : Covered u.c s.c
  backed : s.total ≤ weight s
  bounded : weight s ≤ cap
  precise : u.hub ∣ s.total

def initial : State := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩

theorem empty (u : Ticks) : Valid u initial := by
  constructor <;> simp [Covered, initial, weight]

def netIn (u : Ticks) (x y z rate : Nat) :=
  contribution x rate u.a + contribution y rate u.b + contribution z rate u.c

def mint (u : Ticks) (s : State) (x y z rate : Nat) : State :=
  ⟨fund s.a x rate u.a, fund s.b y rate u.b, fund s.c z rate u.c,
    s.total + down (netIn u x y z rate) 1 u.hub⟩

def redeem (u : Ticks) (s : State) (burn rate : Nat) : State :=
  ⟨release s.a burn s.total rate u.a, release s.b burn s.total rate u.b,
    release s.c burn s.total rate u.c, s.total - burn⟩

def claim (s : State) : State := ⟨payFees s.a, payFees s.b, payFees s.c, s.total⟩

/-- Overapproximation of committed calls. Additional owner, nonzero,
price target and user balance checks only restrict the allowed traces. -/
inductive Step (u : Ticks) (s : State) : State → Prop
  | deposit (x y z r : Nat) (bps : r < 10000)
      (dx : u.a ∣ x) (dy : u.b ∣ y) (dz : u.c ∣ z)
      (room : weight s + netIn u x y z r ≤ cap) : Step u s (mint u s x y z r)
  | burn (q r : Nat) (bps : r < 10000) (precision : u.hub ∣ q)
      (pos : 0 < s.total) (enough : q ≤ s.total) : Step u s (redeem u s q r)
  | collect : Step u s (claim s)
  | unchanged : Step u s s

variable {u : Ticks} {s next : State}

theorem preserves (h : Valid u s) (op : Step u s next) : Valid u next := by
  obtain ⟨ta, tb, tc, th⟩ := u.positive
  cases op with
  | deposit x y z r bps dx dy dz room =>
    have sum : weight (mint u s x y z r) = weight s + netIn u x y z r := by
      simp only [weight, mint, fund, netIn]
      omega
    refine ⟨fund_covered h.a dx ta bps, fund_covered h.b dy tb bps, fund_covered h.c dz tc bps,
      ?_, by rw [sum]; exact room,
      Nat.dvd_add h.precise (floor_spec _ 1 u.hub (by decide) th).2.2⟩
    rw [sum]
    exact mint_backed _ _ _ _ _ _ h.backed th
  | burn q r bps precision pos enough =>
    have cover := redeem_backed _ _ _ _ _ _ _ _ h.backed pos enough ta tb tc
    refine ⟨(release_covered h.a ta bps pos enough).1, (release_covered h.b tb bps pos enough).1,
      (release_covered h.c tc bps pos enough).1, cover.2.2.2, ?_, Nat.dvd_sub h.precise precision⟩
    apply Nat.le_trans _ h.bounded
    simp only [weight, redeem, release]
    omega
  | collect => exact ⟨(fees_once h.a).1, (fees_once h.b).1, (fees_once h.c).1,
      h.backed, h.bounded, h.precise⟩
  | unchanged => exact h

inductive Reachable (u : Ticks) : State → Prop
  | start : Reachable u initial
  | call {s next : State} : Reachable u s → Step u s next → Reachable u next

theorem invariant (r : Reachable u s) : Valid u s := by
  induction r with
  | start => exact empty u
  | call _ op h => exact preserves h op

structure Target where
  a : Nat
  b : Nat
  c : Nat
  total : a + b + c = 10000

def gap (qty total target : Nat) : Nat :=
  ((↑(10000 * qty) : Int) - ↑(target * total)).natAbs

def distance (s : State) (target : Target) :=
  max (max (gap s.a.basket (weight s) target.a) (gap s.b.basket (weight s) target.b))
    (gap s.c.basket (weight s) target.c)

def OnTarget (s after : State) (target : Target) (tol : Nat) : Prop :=
  distance after target ≤ tol * weight after ∨
    (weight s ≠ 0 ∧ distance after target * weight s ≤ distance s target * weight after)

/-- Each ratio is a bound in basis points, represented by a numerator
and a strictly positive denominator. No integer division is needed. -/
def Within (s : State) (target : Target) (p d : Nat) :=
  distance s target * d ≤ p * weight s

theorem ratio_test (s after : State) (target : Target) (tol : Nat) :
    OnTarget s after target tol ↔
    Within after target tol 1 ∨
      (0 < weight s ∧ ∀ p d, 0 < d → Within s target p d → Within after target p d) := by
  have pos : weight s ≠ 0 ↔ 0 < weight s := by omega
  have first : Within after target tol 1 ↔ distance after target ≤ tol * weight after := by
    simp [Within]
  rw [first, OnTarget, pos]
  constructor
  · rintro (ok | ⟨before, cross⟩)
    · exact .inl ok
    right
    refine ⟨before, ?_⟩
    intro p d _ bound
    unfold Within at *
    apply Nat.le_of_mul_le_mul_right _ before
    have l := Nat.mul_le_mul_right d cross
    have r := Nat.mul_le_mul_right (weight after) bound
    rw [Nat.mul_right_comm (distance after target), Nat.mul_right_comm (distance s target)] at l
    rw [Nat.mul_right_comm p] at r
    exact Nat.le_trans l r
  · rintro (ok | ⟨before, improves⟩)
    · exact .inl ok
    · exact .inr ⟨before, improves (distance s target) (weight s) before (Nat.le_refl _)⟩

theorem first_deposit (after : State) (target : Target) (tol : Nat) :
    OnTarget initial after target tol ↔
      (gap after.a.basket (weight after) target.a ≤ tol * weight after ∧
       gap after.b.basket (weight after) target.b ≤ tol * weight after ∧
       gap after.c.basket (weight after) target.c ≤ tol * weight after) := by
  simp only [OnTarget, distance, Nat.max_le, and_assoc]
  simp [weight, initial]

private theorem gap_le {amount total target : Nat} (within : amount ≤ total)
    (bps : target ≤ 10000) : gap amount total target ≤ 10000 * total := by
  have upper := Nat.mul_le_mul_right total bps
  unfold gap
  omega

theorem distance_bound (s : State) (target : Target) : distance s target ≤ 10000 * weight s := by
  have := target.total
  unfold distance weight
  rw [Nat.max_le, Nat.max_le]
  exact ⟨⟨gap_le (by omega) (by omega), gap_le (by omega) (by omega)⟩,
    gap_le (by omega) (by omega)⟩

set_option exponentiation.threshold 512 in
/-- Both cross products and the tolerance test stay strictly below the
signed 512-bit limit under the basket cap in mint_terms. -/
theorem target_arithmetic {after : State} {tol : Nat} (target : Target)
    (beforeCap : weight s ≤ cap) (afterCap : weight after ≤ cap) (bps : tol ≤ 10000) :
    distance after target * weight s < 2^511 ∧
    distance s target * weight after < 2^511 ∧ tol * weight after < 2^511 := by
  have bound : 10000 * cap * cap < 2^511 := by decide
  have single : 10000 * cap < 2^511 := by decide
  have cross {x y : State} (a : weight x ≤ cap) (b : weight y ≤ cap) :
      distance x target * weight y < 2^511 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_trans (distance_bound x target)
      (Nat.mul_le_mul_left _ a)) b) bound
  exact ⟨cross afterCap beforeCap, cross beforeCap afterCap,
    Nat.lt_of_le_of_lt (Nat.mul_le_mul bps afterCap) single⟩

namespace Extracted

def limit : Nat := 10000000000000000000000000000000000000000000000 * 10^28
def units28 (amount : Nat) := amount

def target_gap (units total target_bps : Nat) : Nat :=
  ((↑(10000 * units) : Int) - ↑(target_bps * total)).natAbs

def largest_target_gap (target : Target) (usdt usdc kusd : Nat) : Nat :=
  let total := ((usdt + usdc) + kusd)
  (max (max (target_gap usdt total target.a) (target_gap usdc total target.b)) (target_gap kusd total target.c))

def deposit_on_target (s : State) (target : Target) (tol : Nat) (net_usdt net_usdc net_kusd : Nat) : Prop :=
  let usdt_before := (units28 s.a.basket)
  let usdc_before := (units28 s.b.basket)
  let kusd_before := (units28 s.c.basket)
  let total_before := ((usdt_before + usdc_before) + kusd_before)
  let usdt_after := (usdt_before + (units28 net_usdt))
  let usdc_after := (usdc_before + (units28 net_usdc))
  let kusd_after := (kusd_before + (units28 net_kusd))
  let total_after := ((usdt_after + usdc_after) + kusd_after)
  let gap_after := (largest_target_gap target usdt_after usdc_after kusd_after)
  if gap_after ≤ (tol * total_after) then True else
  if total_before = 0 then False else
  (gap_after * total_before) ≤ ((largest_target_gap target usdt_before usdc_before kusd_before) * total_after)

end Extracted

theorem cap_matches : Extracted.limit = cap := by decide

/-- With precise amounts, the source decision for the three actual net
contributions is equivalent to the rational test on the post-mint basket. -/
theorem extracted_test (target : Target) (x y z tol : Nat) :
    Extracted.deposit_on_target s target tol (contribution x rate u.a)
      (contribution y rate u.b) (contribution z rate u.c) ↔
    Within (mint u s x y z rate) target tol 1 ∨
      (0 < weight s ∧ ∀ p d, 0 < d → Within s target p d →
        Within (mint u s x y z rate) target p d) := by
  rw [← ratio_test]
  change (if distance (mint u s x y z rate) target ≤ tol * weight (mint u s x y z rate)
    then True else if weight s = 0 then False else
    distance (mint u s x y z rate) target * weight s ≤
      distance s target * weight (mint u s x y z rate)) ↔ _
  unfold OnTarget
  split
  · rename_i h
    simp [h]
  · rename_i h
    by_cases e : weight s = 0 <;> simp [e, h]

end SoraSwap.N3x
