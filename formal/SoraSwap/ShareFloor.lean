/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PositionIsolation

/-!
A mint floors to one share tick of 10⁻²⁸. If a bin's supply could fall to
a few ticks, one tick could be worth a large part of the next deposit and
that deposit's rounding loss would go to the remaining owners. The pool
therefore keeps every position empty or at least 10¹⁶ ticks large. These
theorems carry that rule through every reachable history and turn it into
a bound on what rounding can take from any deposit, whatever others did
before it. The assumptions are those of LiquidityHistory.
-/
namespace SoraSwap.ShareFloor

open BinFees (value scale)
open BinLedger (Bin)
open Liquidity (Side Request Terms Market)
open Liquidity.Projection

def floor : Nat := 10^16

/-- Every position of a bin is empty or at least one floor large. -/
def Sized (b : Bin) : Prop := ∀ p ∈ b.positions, sized p.shares = true

theorem sized_iff (q : Nat) : sized q = true ↔ q = 0 ∨ floor ≤ q := by
  simp [sized, floor]

private theorem supply_floor {ps : List BinFees.Position}
    (each : ∀ p ∈ ps, sized p.shares = true) :
    BinFees.supply ps = 0 ∨ floor ≤ BinFees.supply ps := by
  induction ps with
  | nil => exact .inl rfl
  | cons p ps ih =>
    have head := (sized_iff _).mp (each p List.mem_cons_self)
    have tail := ih fun q mem => each q (.tail _ mem)
    simp only [BinFees.supply, List.map_cons, List.sum_cons] at *
    omega

/-- A live bin always has at least one floor of issued ticks, so one tick
is never more than 10⁻¹⁶ of the bin. -/
theorem live_supply {b : Bin} (valid : BinLedger.Valid b) (each : Sized b)
    (live : 0 < b.total) : floor ≤ b.total := by
  have total := valid.issued
  have whole := supply_floor each
  omega

variable {n : Nat} {m venue : SwapHistory.Market n} {a z : SwapHistory.State n}
  {cfg : LiquidityHistory.Config n}

private theorem stored {b q : Bin} {c : BinCache.Pool} {l : Ledger.State n} {k : Int}
    (old : ∀ j d, Sized (a.inventory j d)) (base : Sized b) (quote : Sized q) :
    ∀ j d, Sized ((LiquidityHistory.posted a k b q c l).inventory j d) := by
  intro j d
  simp only [LiquidityHistory.posted, LiquidityHistory.store]
  split
  · split <;> assumption
  · exact old j d

private theorem replaced {b c : Side} (old : Sized b.bin) (left : c.left = b.left)
    (right : c.right = b.right) (size : sized c.current.shares = true) : Sized c.bin := by
  intro p mem
  simp only [Side.bin, left, right, List.mem_append, List.mem_cons] at mem
  rcases mem with mem | rfl | mem
  · exact old p (by simp [Side.bin, mem])
  · exact size
  · exact old p (by simp [Side.bin, mem])

private theorem sides {k : Int} {b q : Side} (row : LiquidityHistory.Row m a k b q)
    (old : ∀ j d, Sized (a.inventory j d)) : Sized b.bin ∧ Sized q.bin :=
  ⟨row.base ▸ old k true, row.quote ▸ old k false⟩

private theorem claimed {b : Side} (old : Sized b.bin) (tick : Nat) : Sized (claim b tick).1.bin :=
  replaced old rfl rfl (old b.current (by simp [Side.bin]))

/-- Every deposit, exit, fee claim and trade keeps all positions of all
bins empty or above the floor. There is no path to a position of a few ticks. -/
theorem every_position (h : LiquidityHistory.History cfg venue m a) :
    ∀ k d, Sized (a.inventory k d) := by
  induction h with
  | init => intro k d p mem; simp [LiquidityHistory.empty, BinLedger.empty] at mem
  | allocate _ _ _ old =>
    refine stored old ?_ ?_ <;>
    · intro p mem
      simp only [LiquidityHistory.register, List.mem_cons] at mem
      rcases mem with rfl | mem
      · decide
      · exact old _ _ p mem
  | deposit prior row _ _ size _ _ old =>
    have same := (LiquidityHistory.consistent (LiquidityHistory.preserved prior).sound row).position
    exact stored old (replaced (sides row old).1 rfl rfl size)
      (replaced (sides row old).2 rfl rfl (by rw [same] at size; exact size))
  | redeem prior row _ _ ok _ _ old =>
    have same := (LiquidityHistory.consistent (LiquidityHistory.preserved prior).sound row).position
    unfold withdraw at ok
    dsimp only at ok
    split at ok
    · rename_i guards
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
      have size := guards.2.2.2.2
      exact stored old (replaced (sides row old).1 rfl rfl size)
        (replaced (sides row old).2 rfl rfl (by rw [same] at size; exact size))
    · contradiction
  | claim _ row _ ok _ _ old =>
    obtain ⟨base, quote⟩ := sides row old
    unfold collectPair at ok
    dsimp only at ok
    split at ok <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj ok
    · exact stored old base quote
    · exact stored old (claimed base _) (claimed quote _)
  | swaps _ ops old =>
    intro k d p mem
    rw [(PositionIsolation.swap_growth ops k d).2] at mem
    exact old k d p mem

/-- In a reachable pool the first tick of a live bin is never scarce. -/
theorem reachable_supply (h : LiquidityHistory.History cfg venue m a) {k : Int} {b q : Side}
    (row : LiquidityHistory.Row m a k b q) (live : 0 < b.total) : floor ≤ b.total :=
  live_supply (LiquidityHistory.consistent (LiquidityHistory.preserved h).sound row).baseValid
    (sides row (every_position h)).1 live

variable {r : Request} {b q : Side} {t : Terms} {rb rq shares held : Nat}

/-- What a deposit loses to rounding, in quote-value units multiplied by
the new supply: its net value minus the value of the ticks it received.
The loss is below the value of one tick, and the position it leaves has at
least 10¹⁶ ticks. The loss is thus less than 10⁻¹⁶ of that position. -/
theorem deposit_loss (m : Market r) (ok : accept r rb rq shares = some t)
    (live : 0 < shares) (size : sized (held + t.minted) = true) :
    let net := value (r.base - t.fb) (r.quote - t.fq) r.price
    let after := value (rb + (r.base - t.fb)) (rq + (r.quote - t.fq)) r.price
    t.minted * after ≤ net * (shares + t.minted) ∧
    (net * (shares + t.minted) - t.minted * after) * floor < (held + t.minted) * after := by
  have admitted := Liquidity.admission ok
  have price := (Liquidity.issue_price m admitted).2
  have positive := admitted.positive
  have priced := admitted.priced.resolve_left (Nat.ne_of_gt live)
  dsimp only at price ⊢
  rw [ite_eq_right (Nat.ne_of_gt live)] at price
  have split : value (rb + (r.base - t.fb)) (rq + (r.quote - t.fq)) r.price =
      value rb rq r.price + value (r.base - t.fb) (r.quote - t.fq) r.price := by
    simp only [value, Nat.add_mul]; omega
  rw [split] at price ⊢
  generalize value rb rq r.price = before at *
  generalize value (r.base - t.fb) (r.quote - t.fq) r.price = net at *
  obtain ⟨low, high, _⟩ := price
  have large : floor ≤ held + t.minted :=
    ((sized_iff _).mp size).resolve_left (by omega)
  have exactLow : t.minted * before ≤ net * shares := by
    simp only [Nat.mul_add, Nat.add_mul] at low
    rw [Nat.mul_comm t.minted]; omega
  have exactHigh : net * shares < t.minted * before + before := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at high
    rw [Nat.mul_comm t.minted]; omega
  have loss : net * (shares + t.minted) - t.minted * (before + net) < before := by
    simp only [Nat.mul_add]
    rw [Nat.mul_comm net t.minted]; omega
  refine ⟨?_, ?_⟩
  · simp only [Nat.mul_add]
    rw [Nat.mul_comm net t.minted]; omega
  · calc
      _ < before * floor := Nat.mul_lt_mul_of_pos_right loss (by decide)
      _ ≤ (held + t.minted) * (before + net) := by
        rw [Nat.mul_comm before]
        exact Nat.mul_le_mul large (Nat.le_add_right _ _)

end SoraSwap.ShareFloor
