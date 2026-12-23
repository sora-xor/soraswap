import SoraSwap.Pricing

/-!
Accounting for the list of bins visited by DlmmPool.swap_plan in either
direction. Prices, tick sizes, reserve floors and caps are read before each
fill. The chosen prefix of the index traversal is a parameter. Only a bin
with a positive input and output contributes to the executed fills.
-/
namespace SoraSwap.Bins
open Pricing

structure Bin where
  rate : Rate
  room : Option Nat -- input ticks of remaining capacity, none when uncapped
  available : Nat   -- output ticks above the reserve floor

def offer (b : Bin) (remaining : Nat) : Nat × Nat :=
  let limit := match b.room with
    | none => remaining
    | some room => min remaining room
  fill b.rate limit b.available

theorem constraints (b : Bin) (remaining : Nat) :
    let (used, paid) := offer b remaining
    used ≤ remaining ∧ (∀ cap, b.room = some cap → used ≤ cap) ∧
      paid ≤ b.available ∧ paid ≤ quote b.rate used := by
  have bounds (limit : Nat) :
      let (used, paid) := fill b.rate limit b.available
      used ≤ limit ∧ paid ≤ b.available ∧ paid ≤ quote b.rate used := by
    have h := fill_spec b.rate limit b.available
    cases e : fill b.rate limit b.available with
    | mk x y =>
      rw [e] at h
      exact ⟨h.1, Nat.le_trans (Nat.le_of_eq h.2.1) (Nat.min_le_right _ _), h.2.2.1⟩
  unfold offer
  cases h : b.room with
  | none =>
    have p := bounds remaining
    cases e : fill b.rate remaining b.available
    rw [e] at p
    simpa [e] using p
  | some cap =>
    have p := bounds (min remaining cap)
    cases e : fill b.rate (min remaining cap) b.available
    rw [e] at p
    simp only [Option.some.injEq, forall_eq']
    exact ⟨Nat.le_trans p.1 (Nat.min_le_left _ _), Nat.le_trans p.1 (Nat.min_le_right _ _), p.2⟩

structure Plan where
  remaining : Nat
  output : Nat
  reserves : Nat
  fees : Nat

def plan : List Bin → Nat → Plan
  | [], left => ⟨left, 0, 0, 0⟩
  | b :: bins, left =>
    let (used, paid) := offer b left
    if 0 < used ∧ 0 < paid then
      let tail := plan bins (left - used)
      let deposit := net b.rate used
      ⟨tail.remaining, paid + tail.output, deposit + tail.reserves,
        (used * b.rate.inputTick - deposit) + tail.fees⟩
    else plan bins left

/-- Even at a partial fill the entire input is accounted for. The price
    and fee can vary across bins. All amounts of input use one tick size. -/
theorem accounts (bins : List Bin) (input tick : Nat)
    (same : ∀ b ∈ bins, b.rate.inputTick = tick) :
    let p := plan bins input
    p.remaining ≤ input ∧
      p.reserves + p.fees = (input - p.remaining) * tick ∧
      (p.output = 0 ↔ p.remaining = input) := by
  induction bins generalizing input with
  | nil => simp [plan]
  | cons b bins ih =>
    have common := same b (by simp)
    have tail := fun q => ih q (fun c hc => same c (by simp [hc]))
    have bound := constraints b input
    cases e : offer b input with
    | mk used paid =>
      rw [e] at bound
      simp only [plan, e]
      split
      next positive =>
        obtain ⟨le, allocation, _⟩ := tail (input - used)
        have debit : used ≤ input := bound.1
        have exactFee : net b.rate used ≤ used * b.rate.inputTick := by
          apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm 1000000]
          exact Nat.mul_le_mul_left _ b.rate.fee.2
        have eq : input - (plan bins (input - used)).remaining =
            used + (input - used - (plan bins (input - used)).remaining) := by omega
        dsimp only
        rw [eq, Nat.add_mul, ← allocation, ← common]
        omega
      next => exact tail input

def settle (p : Plan) (input minOut : Nat) (full : Bool) : Option (Nat × Nat) :=
  let used := input - p.remaining
  if used > 0 ∧ (full = true → used = input) ∧ minOut ≤ p.output then
    some (used, p.output)
  else none

theorem accepted {bins : List Bin} {input minOut tick used paid : Nat} {full : Bool}
    (common : ∀ b ∈ bins, b.rate.inputTick = tick)
    (ok : settle (plan bins input) input minOut full = some (used, paid)) :
    0 < used ∧ used ≤ input ∧ (full = true → used = input) ∧
      0 < paid ∧ minOut ≤ paid ∧
      (plan bins input).reserves + (plan bins input).fees = used * tick := by
  obtain ⟨remaining, accounted, positive⟩ := accounts bins input tick common
  simp [settle] at ok
  rcases ok with ⟨⟨debit, allUsed, price⟩, rfl, rfl⟩
  exact ⟨debit, Nat.sub_le _ _, allUsed, by omega, price, accounted⟩

end SoraSwap.Bins
