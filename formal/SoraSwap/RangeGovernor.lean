/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BinIndex
import SoraSwap.SwapArithmetic

/-!
The pool's range governor on successful, representable calls. The index
keys are exactly the registered prices. Reserve balances and minima are
scale-28 integers. The previous link uses BinIndex's reflected coordinates.
-/
namespace SoraSwap.RangeGovernor

open BinIndex
open SwapArithmetic.Projection (available tick)

structure Side where
  reserve : Int → Nat
  minimum : Nat
  scale : Option (Fin 29)

structure Book where
  keys : List Int
  next : Int → Int
  back : Int → Int
  base : Side
  quote : Side

structure Config where
  enabled : Bool
  cadence : Nat
  maxFee : Nat
  target : Int
  maxDrift : Nat

structure State where
  book : Book
  active : Int
  fee : Nat
  due : Nat
  lastSlot : Nat
  action : Nat

def Sound (s : State) := Index s.book.keys s.active s.book.next s.book.back

namespace Projection

def pays (side : Side) (k : Int) :=
  decide (available (side.reserve k) side.minimum (tick side.scale) > 0)

def checkedScan (step : Int → Int) (pay : Int → Bool) (a : Int) : Nat → Int → Option Bool
  | 0, _ => some false
  | n + 1, x =>
    let next := step x
    if next ≤ x then none
    else if next > a then some true
    else if pay next then some false else checkedScan step pay a n next

def checked (b : Book) (a t : Int) : Option Bool :=
  if !b.keys.contains t then some false
  else if t < a then checkedScan b.next (pays b.quote) a 64 t
  else checkedScan b.back (fun k => pays b.base (-k)) (-a) 64 (-t)

def allowed (b : Book) (a t : Int) :=
  b.keys.contains t &&
    if t < a then permits b.next (pays b.quote) a 64 t
    else permits b.back (fun k => pays b.base (-k)) (-a) 64 (-t)

def far (c : Config) (a : Int) :=
  decide (c.maxDrift > 0 ∧ (a - c.target).natAbs > c.maxDrift)

def run (c : Config) (now : Nat) (s : State) : State :=
  if !c.enabled then s
  else if s.due > 0 ∧ now < s.due then s
  else
    let fee := if s.fee > c.maxFee then c.maxFee else s.fee
    let action := if s.fee > c.maxFee then 1 else 0
    let move := far c s.active && allowed s.book s.active c.target
    { s with
      fee := fee
      active := if move then c.target else s.active
      action := action + (if far c s.active then (if move then 2 else 4) else 0)
      lastSlot := now
      due := now + c.cadence }

end Projection

open Projection

private theorem scan_safe {keys : List Int} {step : Int → Int} {a x : Int}
    (h : Valid keys a step) (pay : Int → Bool) (n : Nat) (live : x ∈ keys) :
    checkedScan step pay a n x = some (permits step pay a n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have link := h.links _ (.inr (.inl live))
    simp only [checkedScan, permits, Int.not_le.mpr link.1, ↓reduceIte]
    by_cases beyond : step x > a
    · simp [beyond]
    have mem := link.2.1.resolve_left (by have := h.cursor.2; omega)
    cases pay (step x) <;> simp [beyond, ih mem]

/-- The index-corruption guard cannot reject at any visited link.
    In reflected coordinates the previous-link guard is the same test. -/
theorem no_corrupt_link {s : State} (h : Sound s) (t : Int) :
    checked s.book s.active t = some (allowed s.book s.active t) := by
  by_cases live : t ∈ s.book.keys
  · have member : s.book.keys.contains t = true := List.contains_iff_mem.mpr live
    simp only [checked, allowed, member, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.true_and]
    split
    · exact scan_safe h.next _ _ live
    · exact scan_safe h.previous _ _ (reflected.mpr live)
  · simp [checked, allowed, live]

/-- Even a fractional surplus below one native unit is unspendable. -/
theorem dust (side : Side) (k : Int) :
    pays side k = false ↔ side.reserve k < side.minimum + tick side.scale := by
  have pos : 0 < tick side.scale := Nat.pow_pos (by decide)
  have h := Pricing.floor_spec (side.reserve k - side.minimum) 1 (tick side.scale) (by decide) pos
  simp only [Nat.mul_one] at h
  have lower (hp : 0 < Pricing.down (side.reserve k - side.minimum) 1 (tick side.scale)) :=
    Nat.le_of_dvd hp h.2.2
  unfold pays
  rw [decide_eq_false_iff_not]
  unfold available
  split <;> omega

/-- Each interval includes the old cursor if live and excludes the target. -/
def Clear (b : Book) (a t : Int) :=
  t ∈ b.keys ∧
  (∀ k ∈ b.keys, t < k → k ≤ a →
    b.quote.reserve k < b.quote.minimum + tick b.quote.scale) ∧
  (∀ k ∈ b.keys, a ≤ k → k < t →
    b.base.reserve k < b.base.minimum + tick b.base.scale)

theorem allowed_iff {s : State} (h : Sound s) (t : Int) :
    allowed s.book s.active t = true ↔ Clear s.book s.active t := by
  simp only [allowed, Bool.and_eq_true, List.contains_iff_mem, Clear]
  split
  · rw [governor h.next]
    simp only [dust]
    exact ⟨fun ⟨m,p⟩ => ⟨m,p,by intros; omega⟩, fun ⟨m,p,_⟩ => ⟨m,p⟩⟩
  · rw [← reflected (x := t) (ids := s.book.keys), governor h.previous, reflected]
    constructor
    · rintro ⟨m,p⟩
      refine ⟨m, by intros; omega, ?_⟩
      intro k hk lo hi
      have pay := p (-k) (reflected.mpr hk) (by omega) (by omega)
      simpa only [Int.neg_neg, dust] using pay
    · rintro ⟨m,_,p⟩
      refine ⟨m, ?_⟩
      intro k hk lo hi
      exact (dust _ _).mpr (p (-k) (reflected.mp (by simpa)) (by omega) (by omega))

def Due (c : Config) (now : Nat) (s : State) := c.enabled = true ∧ s.due ≤ now

theorem idle {c : Config} {s : State} {now : Nat} (h : ¬ Due c now s) : run c now s = s := by
  by_cases enabled : c.enabled = true
  · have late : now < s.due := Nat.lt_of_not_ge fun le => h ⟨enabled,le⟩
    simp [run, enabled, late, show 0 < s.due by omega]
  · simp [run, enabled]

/-- The fee clamp is independent of the scan result. A blocked move records
four, a successful move two and a fee change one, additively. -/
theorem due_result {c : Config} {s : State} {now : Nat} (h : Sound s) (ready : Due c now s) :
    let out := run c now s
    out.book = s.book ∧ out.lastSlot = now ∧ out.due = now + c.cadence ∧
    out.fee = min s.fee c.maxFee ∧
    out.active = (if far c s.active && allowed s.book s.active c.target then c.target else s.active) ∧
    out.action = (if s.fee > c.maxFee then 1 else 0) +
      (if far c s.active then (if allowed s.book s.active c.target then 2 else 4) else 0) ∧
    (out.active ≠ s.active ↔ far c s.active = true ∧ Clear s.book s.active c.target) := by
  have diff (hf : far c s.active = true) : c.target ≠ s.active := by
    simp only [far, decide_eq_true_eq] at hf
    intro same
    simp [same] at hf
  simp only [run, ready.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Nat.not_lt.mpr ready.2, and_false, ← allowed_iff h]
  cases hf : far c s.active <;> cases ha : allowed s.book s.active c.target <;>
    simp <;> split <;> first | omega | exact ⟨by omega, diff hf⟩

/-- A new active price has both links. No reserves, prices or links change. -/
theorem preserves {s : State} (h : Sound s) (c : Config) (now : Nat) :
    Sound (run c now s) ∧ (run c now s).book = s.book := by
  by_cases ready : Due c now s
  · obtain ⟨same, _, _, _, _, _, _⟩ := due_result h ready
    refine ⟨?_, same⟩
    unfold Sound
    rw [same]
    rw [(due_result h ready).2.2.2.2.1]
    split
    · rename_i move
      have live := ((allowed_iff h c.target).mp (Bool.and_eq_true_iff.mp move).2).1
      exact ⟨move_cursor h.next live, move_cursor h.previous (reflected.mpr live)⟩
    · exact h
  · rw [idle ready]
    exact ⟨h, rfl⟩

/-- With positive cadence a second tick before the deadline is inert. -/
theorem no_repeat {s : State} {c : Config} {now again : Nat}
    (h : Sound s) (ready : Due c now s) (early : again < now + c.cadence) :
    run c again (run c now s) = run c now s := by
  apply idle
  intro late
  have due := late.2
  rw [(due_result h ready).2.2.1] at due
  exact Nat.not_le.mpr early due

end SoraSwap.RangeGovernor
