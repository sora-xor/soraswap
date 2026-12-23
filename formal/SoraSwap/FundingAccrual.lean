/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PerpsFunding

/-!
The market's funding index advances in proportion to the slots that have
passed, at most one interval at a time. Opens, size changes, closes, keeper
passes and the lifecycle tick all advance it before they change a size.
The index counts whole basis points of the rate. The rest is carried in
units of 1 / interval bps, so no advance rounds anything away. A change of
the interval drops the rest. Slots, prices and rates are read correctly.
-/
namespace SoraSwap.FundingAccrual

namespace Projection

structure Index where
  whole : Int
  rest : Int

def period (interval : Int) : Int := max interval 1

/-- The slots that are due. Each flag is 0 or 1. -/
def funded (enabled safe active passed interval : Int) : Int :=
  enabled * (1 - safe) * active * min passed (period interval)

def advance (x : Index) (rate slots interval : Int) : Index :=
  let accrued := x.rest + rate * slots
  let bps := accrued.tdiv (period interval)
  ⟨x.whole + bps, accrued - bps * period interval⟩

def change (x : Index) : Index := ⟨x.whole, 0⟩

end Projection
open Projection

/-- The remainder never reaches one basis point on either side. -/
def Reduced (x : Index) (interval : Int) : Prop :=
  -period interval < x.rest ∧ x.rest < period interval

/-- The accrued funding in units of 1 / interval bps. -/
def total (x : Index) (interval : Int) : Int := x.whole * period interval + x.rest

variable {x : Index} {rate slots passed interval enabled safe active : Int}

private theorem positive : 0 < period interval := by unfold period; omega

private theorem trunc (a : Int) {b : Int} (pos : 0 < b) :
    -b < a - a.tdiv b * b ∧ a - a.tdiv b * b < b := by
  have split := Int.tmod_add_tdiv_mul a b
  have low := Int.lt_tmod_of_pos a pos
  have high := Int.tmod_lt_of_pos a pos
  omega

/-- One advance adds the rate times the slots exactly. -/
theorem exact : total (advance x rate slots interval) interval =
      total x interval + rate * slots ∧
    Reduced (advance x rate slots interval) interval := by
  refine ⟨?_, trunc (x.rest + rate * slots) positive⟩
  simp only [total, advance, Int.add_mul]
  omega

/-- The rates and slots of successive calls, by anyone. -/
def run (x : Index) (interval : Int) (calls : List (Int × Int)) : Index :=
  calls.foldl (fun x c => advance x c.1 c.2 interval) x

/-- However the slots are split over calls, the sum is the same. Leaving
before the tick or arriving after it therefore avoids no funding. -/
theorem history (calls : List (Int × Int)) :
    total (run x interval calls) interval =
      total x interval + (calls.map fun c => c.1 * c.2).sum := by
  induction calls generalizing x with
  | nil => simp [run]
  | cons c cs ih =>
    have step := (exact (x := x) (rate := c.1) (slots := c.2) (interval := interval)).1
    simp only [run, List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, step, Int.add_assoc]

/-- The index a position is charged by is less than one basis point away
from the exact sum, after any number of calls. -/
theorem whole_bps (reduced : Reduced x interval) :
    x.whole * period interval < total x interval + period interval ∧
    total x interval < x.whole * period interval + period interval := by
  obtain ⟨low, high⟩ := reduced
  simp only [total]
  omega

theorem split (a b : Int) :
    total (advance (advance x rate a interval) rate b interval) interval =
      total (advance x rate (a + b) interval) interval := by
  rw [exact.1, exact.1, exact.1, Int.mul_add, Int.add_assoc]

/-- Without a slot in between, any number of calls leaves the index alone. -/
theorem still (reduced : Reduced x interval) : advance x rate 0 interval = x := by
  have zero : x.rest.tdiv (period interval) = 0 := by
    obtain ⟨low, high⟩ := reduced
    rcases Int.le_total 0 x.rest with pos | neg
    · exact Int.tdiv_eq_zero_of_lt pos high
    · have := Int.tdiv_eq_zero_of_lt (a := -x.rest) (b := period interval) (by omega) (by omega)
      rw [Int.neg_tdiv] at this
      omega
  simp [advance, zero]

/-- While the tick runs, the slots since the last advance are due, at most
one interval of them. Otherwise none are. -/
theorem due (e : enabled = 0 ∨ enabled = 1) (s : safe = 0 ∨ safe = 1)
    (a : active = 0 ∨ active = 1) :
    funded enabled safe active passed interval =
      if enabled = 1 ∧ safe = 0 ∧ active = 1 then min passed (period interval) else 0 := by
  rcases e with rfl | rfl <;> rcases s with rfl | rfl <;> rcases a with rfl | rfl <;> simp [funded]

/-- A paused market, safe mode or a disabled tick stops funding for good:
the slots in between are never charged later than one interval. -/
theorem stopped_index (reduced : Reduced x interval)
    (off : enabled = 0 ∨ safe = 1 ∨ active = 0) :
    advance x rate (funded enabled safe active passed interval) interval = x := by
  have none_ : funded enabled safe active passed interval = 0 := by
    rcases off with rfl | rfl | rfl <;> simp [funded]
  rw [none_, still reduced]

/-- A position opened at the index and touched again in the same slot has
earned and owes nothing, whoever runs the tick in between. -/
theorem no_slot_no_funding (reduced : Reduced x interval) (size entry : Int) (margin : Nat) :
    PerpsFunding.Projection.pending ⟨size, entry, x.whole, margin, 0⟩
      (advance x rate (funded enabled safe active 0 interval) interval).whole = 0 := by
  have none_ : funded enabled safe active 0 interval = 0 := by
    have := positive (interval := interval)
    simp [funded, Int.min_eq_left (Int.le_of_lt this)]
  rw [none_, still reduced]
  simp [PerpsFunding.Projection.pending, PerpsFunding.Projection.gain]

/-- However late a call comes, it adds at most the rate of one interval. -/
theorem bounded (e : enabled = 0 ∨ enabled = 1) (s : safe = 0 ∨ safe = 1)
    (a : active = 0 ∨ active = 1) (later : 0 ≤ passed) :
    0 ≤ funded enabled safe active passed interval ∧
    funded enabled safe active passed interval ≤ period interval ∧
    (rate * funded enabled safe active passed interval).natAbs ≤
      rate.natAbs * (period interval).natAbs := by
  have pos := positive (interval := interval)
  have range : 0 ≤ funded enabled safe active passed interval ∧
      funded enabled safe active passed interval ≤ period interval := by
    rw [due e s a]; split <;> omega
  refine ⟨range.1, range.2, ?_⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A new interval keeps the whole basis points and drops less than one. -/
theorem changed (reduced : Reduced x interval) (next : Int) :
    Reduced (change x) next ∧ (change x).whole = x.whole ∧
    total x interval - period interval < (change x).whole * period interval ∧
    (change x).whole * period interval < total x interval + period interval := by
  have pos := positive (interval := next)
  obtain ⟨low, high⟩ := reduced
  simp only [Reduced, change, total]
  exact ⟨⟨by omega, pos⟩, trivial, by omega, by omega⟩

/-- Reduced indexes stay reduced, starting from registration. -/
theorem registered : Reduced ⟨0, 0⟩ interval := by
  have := positive (interval := interval)
  exact ⟨by show -period interval < 0; omega, this⟩

end SoraSwap.FundingAccrual
