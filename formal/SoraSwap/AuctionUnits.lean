/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionSettlement

/-! Calculate auction quantities in 10⁻²⁸ units, keeping the order of the
    contract's roundings. The settlement model instead counts ticks of
    each delivered asset. The two representations agree for every precision. -/
namespace SoraSwap.AuctionUnits
open AuctionSettlement AuctionSettlement.Projection
open Pricing (down up)

abbrev one : Nat := 10^28
abbrev base (e : Epoch) := unit e.baseScale
abbrev quote (e : Epoch) := unit e.quoteScale
def price (tick : Nat) := tick * 10^22

def ceilAt (x divisor quantum : Nat) := up x (quantum * divisor) * quantum

def smallest (quantum : Nat) := ceilAt one one quantum

def size (e : Epoch) :=
  let raw := ceilAt (smallest (quote e) * one) (price e.tick) (base e)
  if raw ≤ smallest (base e) then 0 else raw

def lots (x size : Nat) :=
  if size = 0 then x
  else
    let count := down (x * one) size one
    down (count * size) one 1

def purchase (e : Epoch) (x : Nat) :=
  if x = 0 ∨ e.tick = 0 then 0 else down (x * one) (price e.tick) (base e)

def value (e : Epoch) (x : Nat) :=
  if x = 0 ∨ e.tick = 0 then 0 else down (x * price e.tick) one (quote e)

def cap (e : Epoch) (o : Slot) :=
  lots (if o.bid then purchase e (o.amount * quote e) else o.amount * base e) (size e)

def allocation (e : Epoch) (amount sideTotal : Nat) :=
  let raw := down (amount * (e.matched * base e)) sideTotal (base e)
  lots raw (size e)

private theorem pos (s : Option (Fin 29)) : 0 < unit s := Nat.pow_pos (by decide)
private theorem onePos : 0 < one := by decide

theorem exact_price (t : Nat) : price t * 1000000 = t * one := by
  rw [price,Nat.mul_assoc]

theorem scale_up (a b k : Nat) (h : 0 < b) (hk : 0 < k) :
    up (a*k) (b*k) = up a b := by
  have same (n : Nat) : up (a*k) (b*k) ≤ n ↔ up a b ≤ n := by
    rw [Pricing.ceil_iff _ _ _ (Nat.mul_pos h hk), Pricing.ceil_iff _ _ _ h, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right_iff hk
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

theorem smallest_eq {q : Nat} (hq : 0 < q) : smallest q = q := by
  unfold smallest ceilAt
  change up (1 * one) (q * one) * q = q
  rw [scale_up _ _ _ hq onePos]
  simp [up,Nat.div_self hq]

theorem size_eq (e : Epoch) (tick : 0 < e.tick) : size e = lot e * base e := by
  have numer : numerator e = base e * e.tick := by simp [numerator,Nat.max_eq_right tick,base]
  have reduce : up (quote e * one) (base e * price e.tick) = up (denominator e) (numerator e) := by
    rw [numer, price, ← Nat.mul_assoc (base e)]
    have align : quote e * one = denominator e * 10^22 := by
      unfold denominator quote
      rw [Nat.mul_assoc]
    rw [align, scale_up _ _ _ (Nat.mul_pos (pos _) tick) (by decide)]
  simp only [size,smallest_eq (pos _),ceilAt,reduce,lot]
  have test (n : Nat) : n * base e ≤ base e ↔ n ≤ 1 := by
    simpa only [Nat.one_mul] using
      (show n * base e ≤ 1 * base e ↔ n ≤ 1 from Nat.mul_le_mul_right_iff (pos _))
  simp only [test]
  split <;> simp

theorem lots_eq (x n q : Nat) (hq : 0 < q) : lots (x*q) (n*q) = whole x n * q := by
  by_cases h : n = 0
  · simp [h,lots,whole]
  have ne := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h) hq)
  simp only [lots,ne,ite_false,whole,h,down,Nat.one_mul,Nat.mul_one]
  rw [Nat.mul_comm one (n*q),Nat.mul_div_mul_right _ _ onePos,
    Nat.mul_div_mul_right _ _ hq, Nat.mul_right_comm _ one, Nat.mul_div_cancel _ onePos,
    ← Nat.mul_assoc]

theorem purchase_eq (e : Epoch) (tick : 0 < e.tick) (a : Nat) :
    purchase e (a * quote e) = a * denominator e / numerator e * base e := by
  by_cases z : a = 0
  · simp [purchase,z]
  have ne := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero z) (pos e.quoteScale))
  simp only [purchase,ne,Nat.ne_of_gt tick, or_self, ite_false,down,numerator,
    Nat.max_eq_right tick,price]
  have align : a * quote e * one = a * denominator e * 10^22 := by
    simp only [denominator,quote,Nat.mul_assoc]
  rw [align,← Nat.mul_assoc (base e),Nat.mul_div_mul_right _ _ (by decide : 0 < 10^22)]

theorem value_eq (e : Epoch) (tick : 0 < e.tick) (a : Nat) :
    value e (a * base e) = cost e a * quote e := by
  by_cases z : a = 0
  · simp [value,z,cost]
  have ne := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero z) (pos e.baseScale))
  simp only [value,ne,Nat.ne_of_gt tick,or_self,ite_false,down,cost,price]
  have align : a * base e * (e.tick * 10^22) = a * numerator e * 10^22 := by
    simp only [numerator,base,Nat.max_eq_right tick,Nat.mul_assoc]
  have denom : quote e * one = denominator e * 10^22 := by
    unfold denominator quote
    rw [Nat.mul_assoc]
  rw [align,denom,Nat.mul_div_mul_right _ _ (by decide : 0 < 10^22)]

theorem cap_eq (e : Epoch) (tick : 0 < e.tick) (o : Slot) :
    cap e o = capacity e o * base e := by
  cases bid : o.bid <;>
    simp only [cap,capacity,bid,Bool.false_eq_true,ite_true,ite_false,purchase_eq e tick,
      size_eq e tick,lots_eq _ _ _ (pos _)]

theorem allocation_eq (e : Epoch) (tick : 0 < e.tick) (i total : Nat) :
    allocation e (i * base e) (total * base e) = portion e total i * base e := by
  have p := pos e.baseScale
  have reduce : i * base e * (e.matched * base e) / (base e * (total * base e)) =
      i * e.matched / total := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc (base e), Nat.mul_div_mul_right _ _ p,
      Nat.mul_right_comm i,Nat.mul_comm (base e), Nat.mul_div_mul_right _ _ p]
  unfold allocation portion
  simp only [down, reduce, size_eq e tick, lots_eq _ _ _ p]

def earlier (e : Epoch) (bid : Bool) (pre : List Slot) :=
  (pre.map fun x =>
    if x.status ≠ 2 ∧ x.bid = bid ∧ crosses e x then cap e x else 0).sum

theorem earlier_eq (e : Epoch) (tick : 0 < e.tick) (bid : Bool) (pre : List Slot) :
    earlier e bid pre = prior e bid pre * base e := by
  induction pre with
  | nil => simp [earlier,prior]
  | cons o os ih =>
    simp only [earlier,prior,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    rw [ih]
    split <;> simp [cap_eq e tick]

def delta (e : Epoch) (o : Slot) (pre : List Slot) : Nat × Nat :=
  if skipped e o then (0,0)
  else
    let i := earlier e o.bid pre
    let volume := total e o * base e
    let before := allocation e i volume
    let after := allocation e (i + cap e o) volume
    (after - before,value e after - value e before)

theorem delta_eq (e : Epoch) (o : Slot) (pre : List Slot) :
    delta e o pre = ((fill e o pre).1 * base e, (fill e o pre).2 * quote e) := by
  by_cases noFill : skipped e o = true
  · simp [delta,fill,noFill]
  have tick : 0 < e.tick := by simp [skipped] at noFill; omega
  simp only [delta,fill,noFill,Bool.false_eq_true,ite_false,earlier_eq e tick,cap_eq e tick,
    ← Nat.add_mul, allocation_eq e tick, value_eq e tick,Nat.sub_mul]

/-- The executed quantity divisions have positive divisors, and the two
    cumulative differences, and the retained deposit, do not underflow. -/
theorem safe (e : Epoch) (o : Slot) (pre : List Slot) (bound : Bounded e)
    (active : skipped e o = false) :
    let i := earlier e o.bid pre
    let volume := total e o * base e
    let before := allocation e i volume
    let after := allocation e (i + cap e o) volume
    0 < price e.tick ∧ 0 < volume ∧ before ≤ after ∧ value e before ≤ value e after ∧
    (if o.bid then (delta e o pre).2 ≤ o.amount * quote e
     else (delta e o pre).1 ≤ o.amount * base e) := by
  have tick : 0 < e.tick := by simp [skipped] at active; omega
  have ok := affordable e o pre bound
  simp only [affordableCheck,active,Bool.false_eq_true,false_or,decide_eq_true_eq] at ok
  have mono (x y : Nat) (le : x ≤ y) : portion e (total e o) x ≤ portion e (total e o) y := by
    have raw := Nat.div_le_div_right (Nat.mul_le_mul_right e.matched le) (c := total e o)
    unfold portion whole
    split
    · exact raw
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right raw)
  simp only [earlier_eq e tick, cap_eq e tick, ← Nat.add_mul,allocation_eq e tick,
    value_eq e tick,delta_eq]
  have h := mono _ _ (Nat.le_add_right (prior e o.bid pre) (capacity e o))
  refine ⟨Nat.mul_pos tick (by decide),Nat.mul_pos ok.1 (pos _),Nat.mul_le_mul_right _ h,?_,?_⟩
  · exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))
  · split <;> rename_i side <;> simp only [side,Bool.false_eq_true,ite_true,ite_false] at ok <;>
      exact Nat.mul_le_mul_right _ ok.2

open Ledger (Asset State Admit)

theorem paid {n : Nat} {auth : Admit n} {s t : State n} {e : Epoch} {o : Slot}
    {pre : List Slot} {caller owner vault : Fin n} {b q : Asset} {r : Receipt}
    (positive : 0 < o.amount) (different : b ≠ q)
    (ok : settle auth s e o pre caller owner vault b q = some (r,t)) :
    let f := delta e o pre
    Frame s t b q ∧ r.status = 3 ∧ owner = caller ∧
    if o.bid then
      Paid s t vault owner b f.1 ∧ Paid s t vault owner q (o.amount * quote e - f.2) ∧
      returned e o r = f.1
    else
      Paid s t vault owner q f.2 ∧ Paid s t vault owner b (o.amount * base e - f.1) ∧
      returned e o r = f.2 := by
  obtain ⟨_,owns,_,_,status,effects,_⟩ := settlement positive different ok
  rw [delta_eq]
  obtain ⟨frame,_,h⟩ := effects
  refine ⟨frame,status,owns,?_⟩
  cases side : o.bid <;> simp only [side,Bool.false_eq_true,ite_true,ite_false] at h ⊢
  · obtain ⟨_,_,sum,ret,sold,refund⟩ := h
    have diff : o.amount - (fill e o pre).1 = r.baseRefund := by omega
    rw [← Nat.sub_mul,diff]
    exact ⟨sold,refund,ret⟩
  · obtain ⟨_,_,sum,ret,bought,refund⟩ := h
    have diff : o.amount - (fill e o pre).2 = r.quoteRefund := by omega
    rw [← Nat.sub_mul,diff]
    exact ⟨bought,refund,ret⟩

end SoraSwap.AuctionUnits
