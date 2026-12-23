/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionSettlement

/-!
Closing one complete, well-formed slice of EpochAuction.OrderByIndex.
Slots are in storage order with a stable epoch, scale, owner and side.
The list includes cancelled slots still occupying their original index.
Ledger values use 10⁻²⁸ units. Book values are whole ticks of each asset.
-/
namespace SoraSwap.AuctionClose
open AuctionSettlement AuctionSettlement.Projection
open Ledger

namespace Projection

structure Grid where
  lower : Nat
  upper : Nat
  spacing : Nat
  baseScale : Option (Fin 29)
  quoteScale : Option (Fin 29)

def count (g : Grid) := (g.upper - g.lower) / g.spacing + 1

def legal (g : Grid) := 0 < g.lower ∧ g.lower ≤ g.upper ∧ 0 < g.spacing ∧
  (g.upper - g.lower) % g.spacing = 0 ∧ count g ≤ 64

def blank (g : Grid) (tick : Nat) : Epoch :=
  ⟨2, tick, 0, 0, 0, g.baseScale, g.quoteScale⟩

def caps (e : Epoch) (bid : Bool) (xs : List Slot) :=
  xs.map fun o => if o.status = 1 ∧ o.bid = bid ∧ crosses e o then capacity e o else 0

private theorem lots (e : Epoch) (bid : Bool) (xs : List Slot) :
    (market e).lot ∣ (caps e bid xs).sum := by
  induction xs with
  | nil => exact Nat.dvd_zero _
  | cons o xs ih =>
    rw [caps, List.map_cons, List.sum_cons]
    refine Nat.dvd_add ?_ ih
    split
    · rw [capacity, whole_exact]
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_zero _

def book (g : Grid) (xs : List Slot) (i : Nat) : Clearing.Book :=
  let e := blank g (Clearing.price g.lower g.spacing i)
  ⟨market e, caps e true xs, caps e false xs, lots _ _ _, lots _ _ _⟩

def winner (g : Grid) (xs : List Slot) (i : Nat) : Epoch :=
  let b := book g xs i
  { blank g (Clearing.price g.lower g.spacing i) with
    matched := Clearing.volume b, bids := b.bids.sum, asks := b.asks.sum }

def compute (g : Grid) (xs : List Slot) :=
  if xs.any (fun o => o.status == 1) then
    match Clearing.choose (book g xs) (count g) with
    | none => blank g 0
    | some i => winner g xs i
  else blank g 0

/-- Nothing written, or a close with the four clearing fields and close slot.
    The second value records an explicit disable of the native trigger. -/
structure Action where
  write : Option (Epoch × Nat)
  disable : Bool

def close (g : Grid) (xs : List Slot) (native : Bool) (status deadline now : Nat) : Option Action :=
  if status ≠ 1 then
    if native then some ⟨none, true⟩ else none
  else if now < deadline then
    if native then some ⟨none, false⟩ else none
  else some ⟨some (compute g xs, now), native⟩

end Projection

open Projection

def Ready (xs : List Slot) :=
  xs.length ≤ 64 ∧ ∀ o ∈ xs, 0 < o.amount ∧ (o.status = 1 ∨ o.status = 2)

variable {g : Grid} {xs : List Slot} {e : Epoch} {now deadline status time : Nat}
  {native disable : Bool}

theorem writes : close g xs native status deadline now = some ⟨some (e, time), disable⟩ ↔
    status = 1 ∧ deadline ≤ now ∧ e = compute g xs ∧ time = now ∧ disable = native := by
  unfold close
  split
  · split <;> simp_all
  · split
    · split <;> simp_all <;> omega
    · simp_all; grind

theorem early (h : now < deadline) :
    close g xs false 1 deadline now = none ∧
    close g xs true 1 deadline now = some ⟨none, false⟩ := by simp [close, h]

theorem inactive (h : status ≠ 1) :
    close g xs false status deadline now = none ∧
    close g xs true status deadline now = some ⟨none, true⟩ := by simp [close, h]

private theorem compute_eq (g : Grid) (xs : List Slot) :
    compute g xs = match Clearing.choose (book g xs) (count g) with
      | none => blank g 0
      | some i => winner g xs i := by
  unfold compute
  split
  · rfl
  rename_i empty
  simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at empty
  have zero (i : Nat) (_ : i < count g) : Clearing.volume (book g xs i) = 0 := by
    have none (e : Epoch) (bid : Bool) : (caps e bid xs).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons o xs ih =>
        have h := empty o (by simp)
        have rest := ih (by intro a ha; exact empty a (by simp [ha]))
        simpa [caps, h] using rest
    simp only [Clearing.volume, book, none, Nat.min_self]
  rw [(Clearing.no_trade _ _).mpr zero]

theorem optimal (config : legal g) :
    (compute g xs).status = 2 ∧ Bounded (compute g xs) ∧
    ((compute g xs = blank g 0 ∧ ∀ i < count g, Clearing.volume (book g xs i) = 0) ∨
     ∃ i < count g, compute g xs = winner g xs i ∧
       0 < (compute g xs).matched ∧ g.lower ≤ (compute g xs).tick ∧
       (compute g xs).tick ≤ g.upper ∧
       ∀ j < count g, Clearing.volume (book g xs j) ≤ (compute g xs).matched ∧
         (Clearing.volume (book g xs j) = (compute g xs).matched →
            Clearing.gap (book g xs i) ≤ Clearing.gap (book g xs j))) := by
  rw [compute_eq]
  cases pick : Clearing.choose (book g xs) (count g) with
  | none => exact ⟨rfl, ⟨Nat.le_refl _, Nat.le_refl _⟩, .inl ⟨rfl, (Clearing.no_trade ..).mp pick⟩⟩
  | some i =>
    obtain ⟨_, order, step, aligned, cap⟩ := config
    obtain ⟨idx, positive, best⟩ := Clearing.winning pick
    have range := (Clearing.grid _ _ _ step order (Nat.dvd_of_mod_eq_zero aligned) cap).2.2 i
    exact ⟨rfl, volume_bound _ (book g xs i) rfl rfl rfl,
      .inr ⟨i, idx, rfl, positive, Nat.le_add_right _ _, range.mp idx, best⟩⟩

def sideTotal (e : Epoch) (bid : Bool) := if bid then e.bids else e.asks

def progress (e : Epoch) (bid : Bool) (xs : List Slot) : Nat × Nat :=
  let a := portion e (sideTotal e bid) (prior e bid xs)
  (a, cost e a)

/-- The aggregate fill uses both actual closed totals, with all cancelled
    and noncrossing slots still present at their original indices. -/
theorem endpoint (config : legal g) (ready : Ready xs) (bid : Bool) :
    let e := compute g xs
    progress e bid xs = (e.matched, cost e e.matched) := by
  have alignedPrefix (t : Epoch) : prior t bid xs = (caps t bid xs).sum := by
    unfold prior caps
    congr 1
    apply List.map_congr_left
    intro o member
    rcases (ready.2 o member).2 with h | h <;> simp [h]
  dsimp only
  rcases (optimal (xs := xs) config).2.2 with ⟨none, _⟩ | ⟨i, _, result, positive, _⟩
  · rw [none]
    simp [progress, portion, whole, blank]
  · rw [result] at positive ⊢
    let t := winner g xs i
    let b := book g xs i
    have amount : (market t).lot ∣ t.matched := by
      change b.market.lot ∣ min b.bids.sum b.asks.sum
      rcases Nat.le_total b.bids.sum b.asks.sum with h | h
      · rw [Nat.min_eq_left h]; exact b.bidLots
      · rw [Nat.min_eq_right h]; exact b.askLots
    have exactSide : prior t bid xs = sideTotal t bid := by
      rw [alignedPrefix]
      cases bid <;> rfl
    have pos : 0 < sideTotal t bid := by
      change 0 < min b.bids.sum b.asks.sum at positive
      cases bid
      · exact Nat.lt_of_lt_of_le positive (Nat.min_le_right _ _)
      · exact Nat.lt_of_lt_of_le positive (Nat.min_le_left _ _)
    have last : portion t (sideTotal t bid) (prior t bid xs) = t.matched := by
      rw [portion, exactSide, Nat.mul_div_cancel_left _ pos, whole_exact, Nat.div_mul_cancel amount]
    change progress t bid xs = (t.matched, cost t t.matched)
    rw [progress, last]

def deposit (o : Slot) : Nat × Nat :=
  if o.status = 1 then (if o.bid then (0,o.amount) else (o.amount,0)) else (0,0)

def due (e : Epoch) (pre : List Slot) (o : Slot) : Nat × Nat :=
  if o.status = 1 then
    let f := fill e o pre
    if o.bid then (f.1, o.amount - f.2) else (o.amount - f.1, f.2)
  else (0,0)

def locked : List Slot → Nat × Nat
  | [] => (0,0)
  | o :: xs => ((deposit o).1 + (locked xs).1, (deposit o).2 + (locked xs).2)

def pending (e : Epoch) (pre : List Slot) : List Slot → Nat × Nat
  | [] => (0,0)
  | o :: xs =>
    let rest := pending e (pre ++ [o]) xs
    ((due e pre o).1 + rest.1, (due e pre o).2 + rest.2)

private theorem mono (e : Epoch) (t x y : Nat) (h : x ≤ y) :
    portion e t x ≤ portion e t y ∧ cost e (portion e t x) ≤ cost e (portion e t y) := by
  have inc : portion e t x ≤ portion e t y := by
    simp only [portion, whole_exact]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h)))
  exact ⟨inc, Nat.div_le_div_right (Nat.mul_le_mul_right _ inc)⟩

private theorem prior_append (e : Epoch) (bid : Bool) (pre : List Slot) (o : Slot) :
    prior e bid (pre ++ [o]) = prior e bid pre +
      if o.status ≠ 2 ∧ o.bid = bid ∧ crosses e o then capacity e o else 0 := by
  simp [prior]

def plus (a b : Nat × Nat) := (a.1 + b.1, a.2 + b.2)

private theorem shift {x y : Nat × Nat} (a : x.1 ≤ y.1) (b : x.2 ≤ y.2) :
    y = plus x (y.1 - x.1, y.2 - x.2) := by
  simp only [plus, Nat.add_sub_of_le a, Nat.add_sub_of_le b]

private theorem step_add (e : Epoch) (pre : List Slot) (o : Slot)
    (live : o.status = 1) (hit : crosses e o) (run : skipped e o = false) :
    progress e o.bid (pre ++ [o]) = plus (progress e o.bid pre) (fill e o pre) := by
  have add : prior e o.bid (pre ++ [o]) = prior e o.bid pre + capacity e o := by
    rw [prior_append, ite_eq_left (show o.status ≠ 2 ∧ o.bid = o.bid ∧ crosses e o from
      ⟨by omega, rfl, hit⟩)]
  let p := prior e o.bid pre
  let q := p + capacity e o
  let eval := fun n => (portion e (total e o) n, cost e (portion e (total e o) n))
  have inc := mono e (total e o) p q (Nat.le_add_right _ _)
  have fillEq : fill e o pre = ((eval q).1 - (eval p).1, (eval q).2 - (eval p).2) := by
    simp only [fill, run, Bool.false_eq_true, ite_false, eval, p, q]
  rw [fillEq]
  simp only [progress, add, sideTotal, total] at *
  exact shift (x := eval p) (y := eval q) inc.1 inc.2

private theorem step_skip (e : Epoch) (pre : List Slot) (o : Slot) (bid : Bool)
    (off : ¬(o.status ≠ 2 ∧ o.bid = bid ∧ crosses e o)) :
    progress e bid (pre ++ [o]) = progress e bid pre := by
  have eq : prior e bid (pre ++ [o]) = prior e bid pre := by
    rw [prior_append, ite_eq_right off, Nat.add_zero]
  simp only [progress, eq]


private theorem progress_zero (trade : e.matched = 0) (b : Bool) (xs : List Slot) :
    progress e b xs = (0,0) := by
  have zero (x y : Nat) : portion e x y = 0 := by
    rw [portion, whole_exact, trade, Nat.mul_zero, Nat.zero_div, Nat.zero_div, Nat.zero_mul]
  have free : cost e 0 = 0 := by rw [cost, Nat.zero_mul, Nat.zero_div]
  simp only [progress, zero, free]

private theorem skip_zero (e : Epoch) (pre : List Slot) (o : Slot) (ok : skipped e o = true) :
    fill e o pre = (0,0) := by simp only [fill, ok, ite_true]

private theorem plus_zero (a : Nat × Nat) : plus a (0,0) = a := by
  simp [plus]

private theorem step_live (price : e.matched ≠ 0 → 0 < e.tick)
    (pre : List Slot) (o : Slot) (live : o.status = 1) :
    progress e o.bid (pre ++ [o]) = plus (progress e o.bid pre) (fill e o pre) := by
  by_cases cross : crosses e o
  · by_cases trade : e.matched = 0
    · have skip : skipped e o = true := by simp [skipped, trade]
      rw [skip_zero e pre o skip, plus_zero]
      exact (progress_zero trade _ _).trans (progress_zero trade _ _).symm
    · exact step_add e pre o live cross (by simp [skipped, cross, trade, Nat.ne_of_gt (price trade)])
  · have skip : skipped e o = true := by simp [skipped, cross]
    rw [skip_zero e pre o skip, plus_zero]
    exact step_skip e pre o _ (fun h => cross h.2.2)

private theorem advance (price : e.matched ≠ 0 → 0 < e.tick)
    (pre : List Slot) (o : Slot) (valid : o.status = 1 ∨ o.status = 2) (bid : Bool) :
    progress e bid (pre ++ [o]) =
      if o.status = 1 ∧ o.bid = bid then plus (progress e bid pre) (fill e o pre)
      else progress e bid pre := by
  split
  · rename_i hit
    obtain ⟨live,rfl⟩ := hit
    exact step_live price pre o live
  · rename_i off
    exact step_skip _ _ _ _ fun h => off ⟨valid.resolve_right h.1, h.2.1⟩

def Accounts (beforeBid beforeAsk afterBid afterAsk pay fund : Nat × Nat) : Prop :=
  pay.1 + afterAsk.1 + beforeBid.1 = fund.1 + afterBid.1 + beforeAsk.1 ∧
  pay.2 + afterBid.2 + beforeAsk.2 = fund.2 + afterAsk.2 + beforeBid.2

private theorem account_step (price : e.matched ≠ 0 → 0 < e.tick) (bound : Bounded e)
    (pre : List Slot) (o : Slot) (valid : o.status = 1 ∨ o.status = 2) :
    Accounts (progress e true pre) (progress e false pre) (progress e true (pre ++ [o]))
      (progress e false (pre ++ [o])) (due e pre o) (deposit o) := by
  rw [advance price _ _ valid, advance price _ _ valid]
  have budget := (of_decide_eq_true (affordable e o pre bound)).2
  rcases valid with live | cancelled
  · cases side : o.bid <;> simp [Accounts, due, deposit, plus, live, side] at budget ⊢ <;> omega
  · simp [Accounts, cancelled, due, deposit, Nat.add_comm]

private theorem combine {a b c d e f x y z w : Nat × Nat}
    (first : Accounts a b c d x y) (rest : Accounts c d e f z w) :
    Accounts a b e f (plus x z) (plus y w) := by
  simp only [Accounts, plus] at *
  omega

private theorem account_all (price : e.matched ≠ 0 → 0 < e.tick) (bound : Bounded e)
    (pre : List Slot) (valid : ∀ o ∈ xs, o.status = 1 ∨ o.status = 2) :
    Accounts (progress e true pre) (progress e false pre) (progress e true (pre ++ xs))
      (progress e false (pre ++ xs)) (pending e pre xs) (locked xs) := by
  induction xs generalizing pre with
  | nil => simp [Accounts, locked, pending, Nat.add_comm]
  | cons o xs ih =>
    rw [List.forall_mem_cons] at valid
    have h := combine (account_step price bound pre o valid.1) (ih (pre ++ [o]) valid.2)
    simp only [List.append_assoc, List.singleton_append] at h
    exact h

theorem conserved (config : legal g) (ready : Ready xs) :
    pending (compute g xs) [] xs = locked xs := by
  have best := optimal (xs := xs) config
  have price : (compute g xs).matched ≠ 0 → 0 < (compute g xs).tick := by
    intro trade
    rcases best.2.2 with ⟨zero, _⟩ | ⟨_, _, _, _, low, _⟩
    · simp [zero, blank] at trade
    · exact Nat.lt_of_lt_of_le config.1 low
  have all := account_all (xs := xs) price best.2.1 [] (fun o h => (ready.2 o h).2)
  have start (e : Epoch) (b : Bool) : progress e b [] = (0,0) := by
    simp only [progress, prior, List.map_nil, List.sum_nil, portion, whole_exact, cost,
      Nat.zero_mul, Nat.zero_div]
  simp only [Accounts, List.nil_append, start, endpoint config ready] at all
  exact Prod.ext (by omega) (by omega)


/-- Later liabilities stay fixed when this active slot is marked settled. -/
private theorem stable (e : Epoch) (x : Slot) (live : x.status = 1) (l r after : List Slot) :
    pending e (l ++ {x with status := 3} :: r) after = pending e (l ++ x :: r) after := by
  induction after generalizing r with
  | nil => rfl
  | cons o xs ih =>
    simp only [pending, List.append_assoc, List.cons_append, ih, due,
      stable_prefix e o x l r live]

theorem consume (e : Epoch) (x : Slot) (live : x.status = 1) (pre l r : List Slot) :
    pending e pre (l ++ x :: r) =
      plus (due e (pre ++ l) x) (pending e pre (l ++ {x with status := 3} :: r)) := by
  induction l generalizing pre with
  | nil =>
    have tail := stable e x live pre [] r
    simp only [List.append_nil, List.nil_append, pending, tail, plus]
    simp [due]
  | cons o xs ih =>
    have later := ih (pre ++ [o])
    simp only [List.append_assoc, List.singleton_append] at later
    simp only [List.cons_append, pending, later, plus]
    simp only [Nat.add_left_comm]

structure Pool (n : Nat) where
  vault : Fin n
  base : Asset
  quote : Asset
  distinct : base ≠ quote

variable {n : Nat} {p : Pool n} {s t origin : State n} {ys : List Slot}
  {baseExtra quoteExtra k : Nat}

def held (p : Pool n) (e : Epoch) (x y : Nat) (s : State n) (q : Nat × Nat) :=
  s.balance p.base p.vault = x + q.1 * unit e.baseScale ∧
  s.balance p.quote p.vault = y + q.2 * unit e.quoteScale

private theorem paid {o : Slot} {pre : List Slot} {auth : Admit n} {caller owner : Fin n} {r : Receipt}
    (positive : 0 < o.amount)
    (ok : settle auth s e o pre caller owner p.vault p.base p.quote = some (r,t)) :
    o.status = 1 ∧ r.status = 3 ∧
    t.balance p.base p.vault + (due e pre o).1 * unit e.baseScale = s.balance p.base p.vault ∧
    t.balance p.quote p.vault + (due e pre o).2 * unit e.quoteScale = s.balance p.quote p.vault := by
  obtain ⟨_, _, _, active, final, effects, _⟩ := settlement positive p.distinct ok
  refine ⟨active, final, ?_⟩
  obtain ⟨_, _, payment⟩ := effects
  cases bid : o.bid with
  | true =>
    simp only [bid, ite_true] at payment
    obtain ⟨_, _, refund, _, basePaid, quotePaid⟩ := payment
    have eq : o.amount - (fill e o pre).2 = r.quoteRefund := by omega
    simp only [due, active, bid, ite_true, eq]
    exact ⟨basePaid.1, quotePaid.1⟩
  | false =>
    simp only [bid, Bool.false_eq_true, ite_false] at payment
    obtain ⟨_, _, refund, _, quotePaid, basePaid⟩ := payment
    have eq : o.amount - (fill e o pre).1 = r.baseRefund := by omega
    simp only [due, active, bid, ite_true, Bool.false_eq_true, ite_false, eq]
    exact ⟨basePaid.1, quotePaid.1⟩

def liveCount (xs : List Slot) := xs.countP (fun o => o.status == 1)

/-- Count committed payouts only. A rejected call has no effect on either
    component, by AuctionSettlement.commit. The split selects any slot. -/
inductive History (p : Pool n) (e : Epoch) (origin : State n) (initial : List Slot) :
    State n → List Slot → Nat → Prop
  | init : History p e origin initial origin initial 0
  | pay {s t : State n} {l after : List Slot} {o : Slot} {r : Receipt} {k : Nat}
      {caller owner : Fin n} {auth : Admit n} :
      History p e origin initial s (l ++ o :: after) k →
      settle auth s e o l caller owner p.vault p.base p.quote = some (r,t) →
      History p e origin initial t (l ++ {o with status := r.status} :: after) (k+1)

private theorem subtract {earlier later amount remaining extra scale : Nat}
    (balance : earlier = extra + (amount + remaining) * scale)
    (moved : later + amount * scale = earlier) : later = extra + remaining * scale := by
  rw [Nat.add_mul] at balance
  omega

private theorem history (trace : History p e origin xs t ys k)
    (ready : Ready xs) (start : held p e baseExtra quoteExtra origin (pending e [] xs)) :
    held p e baseExtra quoteExtra t (pending e [] ys) ∧
    liveCount ys + k = liveCount xs ∧ ys.length = xs.length ∧ ∀ o ∈ ys, 0 < o.amount := by
  induction trace with
  | init => exact ⟨start, rfl, rfl, fun o h => (ready.2 o h).1⟩
  | @pay s t l after o r k caller owner auth earlier ok ih =>
    obtain ⟨balance, countEq, size, positive⟩ := ih
    obtain ⟨active, final, base, quote⟩ := paid (positive o (by simp)) ok
    rw [final]
    rw [consume e o active [] l after, List.nil_append] at balance
    refine ⟨⟨subtract balance.1 base, subtract balance.2 quote⟩, ?_, ?_, ?_⟩
    · simp [liveCount, List.countP_append, active] at countEq ⊢
      omega
    · simpa using size
    · intro x hx
      rw [List.mem_append, List.mem_cons] at hx
      rcases hx with member | rfl | member
      · exact positive _ (List.mem_append.mpr (.inl member))
      · exact positive o (by simp)
      · exact positive _ (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr member))))

/-- Every settlement order leaves exactly the unpaid claims in custody
    plus any pre-existing balances assigned to other epochs. -/
theorem reserves (config : legal g) (ready : Ready xs)
    (closed : close g xs native status deadline now = some ⟨some (e, time), disable⟩)
    (start : held p e baseExtra quoteExtra origin (locked xs))
    (trace : History p e origin xs t ys k) :
    held p e baseExtra quoteExtra t (pending e [] ys) ∧
    liveCount ys + k = liveCount xs ∧ ys.length ≤ 64 := by
  have eq := (writes.mp closed).2.2.1
  have first : pending e [] xs = locked xs := by rw [eq, conserved config ready]
  obtain ⟨balance, countEq, size, _⟩ := history trace ready (first.symm ▸ start)
  exact ⟨balance, countEq, size ▸ ready.1⟩

private theorem part (e : Epoch) (pre l : List Slot) (o : Slot) (r : List Slot) :
    (due e (pre ++ l) o).1 ≤ (pending e pre (l ++ o :: r)).1 ∧
    (due e (pre ++ l) o).2 ≤ (pending e pre (l ++ o :: r)).2 := by
  induction l generalizing pre with
  | nil => simp [pending]
  | cons x l ih =>
    obtain ⟨base, quote⟩ := ih (pre ++ [x])
    simp only [List.append_assoc, List.singleton_append] at base quote
    simp only [List.cons_append, pending]
    exact ⟨Nat.le_trans base (Nat.le_add_left _ _), Nat.le_trans quote (Nat.le_add_left _ _)⟩

/-- The vault has enough of both assets for any slot, independently of whether
    the next call has an authorized signer and the necessary transfer grants. -/
theorem covered (config : legal g) (ready : Ready xs)
    (closed : close g xs native status deadline now = some ⟨some (e, time), disable⟩)
    (start : held p e baseExtra quoteExtra origin (locked xs))
    {l r : List Slot} {o : Slot} (trace : History p e origin xs t (l ++ o :: r) k) :
    baseExtra + (due e l o).1 * unit e.baseScale ≤ t.balance p.base p.vault ∧
    quoteExtra + (due e l o).2 * unit e.quoteScale ≤ t.balance p.quote p.vault := by
  obtain ⟨⟨base, quote⟩, _⟩ := reserves config ready closed start trace
  obtain ⟨b, q⟩ := part e [] l o r
  rw [base, quote]
  exact ⟨Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _,
    Nat.add_le_add_left (Nat.mul_le_mul_right _ q) _⟩


private theorem all_paid (e : Epoch) (pre : List Slot) (empty : liveCount xs = 0) :
    pending e pre xs = (0,0) := by
  induction xs generalizing pre with
  | nil => rfl
  | cons o xs ih =>
    by_cases active : o.status = 1
    · simp [liveCount, active] at empty
    · have tail : liveCount xs = 0 := by simpa [liveCount, active] using empty
      simp [pending, ih _ tail, due, active]

theorem complete (config : legal g) (ready : Ready xs)
    (closed : close g xs native status deadline now = some ⟨some (e, time), disable⟩)
    (start : held p e baseExtra quoteExtra origin (locked xs))
    (trace : History p e origin xs t ys (liveCount xs)) :
    t.balance p.base p.vault = baseExtra ∧ t.balance p.quote p.vault = quoteExtra ∧
    ∀ o ∈ ys, o.status ≠ 1 := by
  obtain ⟨bal, done, _⟩ := reserves config ready closed start trace
  have empty : liveCount ys = 0 := by omega
  rw [all_paid _ _ empty] at bal
  simp [held] at bal
  unfold liveCount at empty
  have inactive := List.countP_eq_zero.mp empty
  exact ⟨bal.1, bal.2, fun o h active => inactive o h (by simp [active])⟩

namespace Cache

/-- The scanner stores bid and ask totals on a strict improvement only. -/
def totals (b : Clearing.Book) := (b.bids.sum, b.asks.sum)

def scan (f : Nat → Clearing.Book) : Nat → Clearing.Best × Nat × Nat
  | 0 => (⟨0,0,0,0⟩, 0, 0)
  | k+1 =>
    let prev := scan f k
    let b := f k
    (Clearing.update prev.1 b k, if Clearing.Better b prev.1 then totals b else prev.2)

def store (g : Grid) (price amount : Nat) (pair : Nat × Nat) : Epoch :=
  { blank g price with matched := amount, bids := pair.1, asks := pair.2 }

def read (g : Grid) (xs : List Slot) : Epoch :=
  let f := book g xs
  let w := scan f (count g)
  let price := Clearing.price g.lower g.spacing
  let steps := (price w.1.hi - price w.1.lo) / g.spacing / 2
  if w.1.amount = 0 then blank g 0
  else if steps > 0 ∧ Clearing.Tie (f (Clearing.middle w.1)) w.1 then
    store g (price w.1.lo + steps * g.spacing) w.1.amount (totals (f (Clearing.middle w.1)))
  else store g (price w.1.lo) w.1.amount w.2

end Cache

theorem cached (f : Nat → Clearing.Book) (n : Nat) :
    (Cache.scan f n).1 = Clearing.scan f n ∧
    (0 < (Clearing.scan f n).amount → (Cache.scan f n).2 =
      Cache.totals (f (Clearing.scan f n).lo)) := by
  induction n with
  | zero => exact ⟨rfl, fun p => False.elim (Nat.lt_irrefl 0 p)⟩
  | succ n ih =>
    simp only [Cache.scan, Clearing.scan, ih.1, true_and]
    unfold Clearing.update
    split
    · exact fun _ => rfl
    · split <;> exact ih.2

/-- Reading the cached endpoint or recomputing the checked midpoint gives
    exactly the same closed record as the index-based choice. -/
theorem read_eq (config : legal g) : Cache.read g xs = compute g xs := by
  let f := book g xs
  have step := config.2.2.1
  have dist (w : Clearing.Best) :
      (Clearing.price g.lower g.spacing w.hi - Clearing.price g.lower g.spacing w.lo) /
        g.spacing / 2 = (w.hi - w.lo) / 2 := by
    simp only [Clearing.price, Nat.add_sub_add_left, ← Nat.sub_mul, Nat.mul_div_cancel _ step]
  have mid (w : Clearing.Best) := Clearing.midpoint g.lower g.spacing w step
  simp only [dist] at mid
  obtain ⟨same, totals⟩ := cached f (count g)
  have valid := Clearing.scan_correct f (count g)
  rw [compute_eq]
  unfold Cache.read Clearing.choose
  dsimp only
  simp only [show book g xs = f from rfl, same, mid, dist]
  generalize Clearing.scan f (count g) = w at *
  by_cases zero : w.amount = 0
  · simp [zero]
  have positive : 0 < w.amount := Nat.pos_of_ne_zero zero
  obtain ⟨_, _, first, _⟩ := valid.ends positive
  simp only [ite_eq_right zero]
  split
  · rename_i useMid
    rw [← useMid.2.1]
    rfl
  · rw [totals positive, ← first.1]
    rfl

end SoraSwap.AuctionClose
