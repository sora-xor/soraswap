/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapExecution

/-! Effective DLMM price and fee bounds on the successful execution's
actual reserve deltas. Prices and amounts use units of 10⁻²⁸. A capped
fill uses the least payable input, so its excess net is bounded by one
input tick. An uncapped fill floors output by less than one output tick.
The two sources of rounding are kept distinct below. -/
namespace SoraSwap.DlmmExecutionBounds
open SwapExecution (Pool Report execute fills fees deposits)
open SwapArithmetic (Config rate)
open SwapArithmetic.Projection (unit inputTick outputTick)
open IndexedSwap (Fill deposit charge)
open Pricing (Rate net quote)

variable {p : Pool} {amount minimum used paid : Nat} {full : Bool}

def gross (p : Pool) (f : Fill) := f.gross * inputTick p.cfg

def output (p : Pool) (f : Fill) := f.out * outputTick p.cfg

def count (p : Pool) (amount : Nat) := (fills p amount).length

/-- The exact fee is the ceiling at scale 28, separately on each fill. -/
theorem fee (p : Pool) (f : Fill) :
    charge p.book f = Pricing.up (gross p f * p.cfg.fee) 1000000 := by
  let g := gross p f
  let keep := g * (1000000 - p.cfg.fee) / 1000000
  have parts : g * (1000000 - p.cfg.fee) + g * p.cfg.fee = g * 1000000 := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt p.cfg.valid)]
  have lo : keep * 1000000 ≤ g * (1000000 - p.cfg.fee) :=
    Nat.div_mul_le_self _ _
  have hi : g * (1000000 - p.cfg.fee) < (keep + 1) * 1000000 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000)).mp (Nat.lt_succ_self keep)
  change g - keep = Pricing.up (g * p.cfg.fee) 1000000
  apply Nat.le_antisymm
  · have enough := (Pricing.ceil_iff (g * p.cfg.fee) 1000000 _ (by decide)).mp
      (Nat.le_refl _)
    omega
  · rw [Pricing.ceil_iff _ _ _ (by decide)]
    omega

private theorem sumFees (p : Pool) (fs : List Fill) :
    let charged := (fs.map (charge p.book)).sum
    let moved := (fs.map (deposit p.book)).sum + charged
    moved * p.cfg.fee ≤ charged * 1000000 ∧
    charged * 1000000 ≤ moved * p.cfg.fee + fs.length * 999999 ∧
    (p.cfg.fee = 0 → charged = 0) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have h := fee p f
    have lower : gross p f * p.cfg.fee ≤ charge p.book f * 1000000 :=
      (Pricing.ceil_iff _ _ _ (by decide : 0 < 1000000)).mp (Nat.le_of_eq h.symm)
    have upper : charge p.book f * 1000000 ≤ gross p f * p.cfg.fee + 999999 := by
      rw [h,Pricing.up]
      exact Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
    have split : deposit p.book f + charge p.book f = gross p f := by
      refine Nat.add_sub_of_le ?_
      change gross p f * (1000000 - p.cfg.fee) / 1000000 ≤ gross p f
      apply Nat.div_le_of_le_mul
      rw [Nat.mul_comm 1000000]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    dsimp only at ih ⊢
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    simp only [Nat.add_add_add_comm (deposit p.book f) _ (charge p.book f),split,
      Nat.add_mul (gross p f)]
    rw [Nat.add_mul (charge p.book f),Nat.succ_mul,Nat.add_comm (fs.length * 999999),
      Nat.add_add_add_comm (gross p f * p.cfg.fee)]
    refine ⟨Nat.add_le_add lower ih.1,Nat.add_le_add upper ih.2.1,fun zero => ?_⟩
    rw [h,zero,Nat.mul_zero,ih.2.2 zero]
    rfl

theorem totalFees (report : Report p amount minimum used paid full) :
    let once := Pricing.up (used * p.cfg.fee) 1000000
    once ≤ fees p amount ∧ fees p amount < once + count p amount ∧
      (fees p amount = 0 ↔ p.cfg.fee = 0) := by
  obtain ⟨dep,_,charged⟩ := SwapExecution.totals report.records report.updates
  have sums := sumFees p (fills p amount)
  dsimp only at sums ⊢
  rw [← charged,← dep,report.split] at sums
  have nonempty : 0 < (fills p amount).length := by
    have usedPos := report.debit.1
    have eq := report.split
    rw [dep,charged] at eq
    cases h : fills p amount with
    | nil => simp [h] at eq; omega
    | cons => simp
  have once := (Pricing.ceil_iff (used * p.cfg.fee) 1000000 _ (by decide)).mp (Nat.le_refl _)
  refine ⟨(Pricing.ceil_iff _ _ _ (by decide)).mpr sums.1,?_,?_,sums.2.2⟩
  · unfold count
    omega
  · intro none
    have zero : used * p.cfg.fee = 0 := by omega
    exact (Nat.mul_eq_zero.mp zero).resolve_left (Nat.ne_of_gt report.debit.1)

/-- Either the forward quote is paid in full or the cap binds and the
gross input is the least whole input tick that could pay the output. -/
def Exact (p : Pool) (f : Fill) :=
  let b := p.book f.key
  f.out ≤ quote b.rate f.gross ∧
    (f.out = quote b.rate f.gross ∨
      (f.out = b.available ∧ f.gross = Pricing.required b.rate f.out ∧
        ∀ smaller, smaller < f.gross → quote b.rate smaller < f.out))

private theorem origin (book : IndexedSwap.Book) (ks : List Int) (g : Nat) (f : Fill)
    (mem : f ∈ IndexedSwap.receipts book ks g) :
    ∃ limit, Pricing.fill (book f.key).rate limit (book f.key).available = (f.gross,f.out) := by
  induction ks generalizing g with
  | nil => contradiction
  | cons k ks ih =>
    rw [IndexedSwap.receipts] at mem
    cases eq : Bins.offer (book k) g with
    | mk u v =>
      rw [eq] at mem
      dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨_,eq⟩
        · exact ih _ later
      · exact ih _ mem

theorem exactFill {f : Fill} (hit : f ∈ fills p amount) : Exact p f := by
  obtain ⟨limit,eq⟩ := origin p.book _ _ f hit
  have spec := Pricing.fill_spec (p.book f.key).rate limit (p.book f.key).available
  rw [eq] at spec
  refine ⟨spec.2.2.1,?_⟩
  unfold Pricing.fill at eq
  split at eq
  · rename_i cap
    obtain ⟨g,y⟩ := Prod.mk.inj eq
    have minimal := (Pricing.inverse _ _ _).mpr cap
    rw [Nat.min_eq_right minimal, y] at g
    exact .inr ⟨y.symm,g.symm,spec.2.2.2 cap⟩
  · obtain ⟨g,y⟩ := Prod.mk.inj eq
    exact .inl (g ▸ y.symm)

/-- The fee-adjusted deposit can grow by at most one input tick when
one more gross tick is consumed. -/
private theorem nextNet (r : Rate) (g : Nat) :
    net r (g+1) ≤ net r g + r.inputTick := by
  have h := Nat.mul_le_mul_left r.inputTick r.fee.2
  unfold net
  rw [Nat.succ_mul,Nat.add_mul]
  apply Nat.le_trans
    (Nat.div_le_div_right (Nat.add_le_add_left h (g * r.inputTick * r.keepPips)))
  rw [Nat.add_mul_div_right _ _ (by decide : 0 < 1000000)]
  exact Nat.le_refl _

/-- Value compared in a common denominator. The first alternative
allows only the final output floor. The second represents a cap. -/
def Rounding (p : Pool) (f : Fill) :=
  let r := (p.book f.key).rate
  let d := deposit p.book f
  let y := output p f
  y * r.priceDen ≤ d * r.priceNum ∧
    (d * r.priceNum < (y + outputTick p.cfg) * r.priceDen ∨
      d * r.priceNum < y * r.priceDen + inputTick p.cfg * r.priceNum)

theorem rounding {f : Fill} (hit : f ∈ fills p amount) : Rounding p f := by
  let r := (p.book f.key).rate
  obtain ⟨le,cases⟩ := exactFill hit
  change f.out ≤ net r f.gross * r.priceNum / (r.outputTick * r.priceDen) at le
  have pos := Nat.mul_pos r.ticks.2 r.price.2
  have lower := (Nat.le_div_iff_mul_le pos).mp le
  rw [← Nat.mul_assoc] at lower
  refine ⟨lower,?_⟩
  rcases cases with forward|⟨_,_,minimal⟩
  · have lt : net r f.gross * r.priceNum / (r.outputTick * r.priceDen) < f.out + 1 := by
      rw [forward]; exact Nat.lt_succ_self _
    have hi := (Nat.div_lt_iff_lt_mul pos).mp lt
    rw [← Nat.mul_assoc,Nat.succ_mul] at hi
    exact .inl hi
  · have safe := (IndexedSwap.receipt_bounds p.book _ _).2 f hit
    have hg : f.gross - 1 + 1 = f.gross := Nat.sub_add_cancel safe.1
    have hi := (Nat.div_lt_iff_lt_mul pos).mp
      (minimal (f.gross - 1) (Nat.sub_lt safe.1 (by decide)))
    rw [← Nat.mul_assoc] at hi
    have step := nextNet r (f.gross - 1)
    rw [hg] at step
    have inc := Nat.mul_le_mul_right r.priceNum step
    rw [Nat.add_mul] at inc
    exact .inr (Nat.lt_of_le_of_lt inc (Nat.add_lt_add_right hi _))

private theorem upper {x y n d a b : Nat} (positive : 0 < d)
    (payable : y * d ≤ x * n) (price : n * b ≤ a * d) : y * b ≤ x * a := by
  apply Nat.le_of_mul_le_mul_right _ positive
  have first := Nat.mul_le_mul_right b payable
  rw [Nat.mul_assoc x] at first
  have h := Nat.le_trans first (Nat.mul_le_mul_left x price)
  rw [Nat.mul_right_comm y d b,← Nat.mul_assoc x] at h
  exact h

private theorem lower {x y n d a b : Nat} (den : 0 < b)
    (payable : x * n < y * d) (price : a * d ≤ n * b) : x * a < y * b := by
  have lo := Nat.mul_le_mul_left x price
  rw [← Nat.mul_assoc,← Nat.mul_assoc] at lo
  have h := Nat.lt_of_le_of_lt lo (Nat.mul_lt_mul_of_pos_right payable den)
  rw [Nat.mul_right_comm y d b] at h
  exact Nat.lt_of_mul_lt_mul_right h

private theorem marginal {f : Fill} {a b u v : Nat} (hit : f ∈ fills p amount)
    (den : 0 < b)
    (bottom : a * (p.book f.key).rate.priceDen ≤ (p.book f.key).rate.priceNum * b)
    (top : (p.book f.key).rate.priceNum * v ≤ u * (p.book f.key).rate.priceDen) :
    output p f * v ≤ deposit p.book f * u ∧
    deposit p.book f * a < output p f * b +
      max (outputTick p.cfg * b) (inputTick p.cfg * a) := by
  let r := (p.book f.key).rate
  obtain ⟨afford,gap⟩ := rounding hit
  refine ⟨upper r.price.2 afford top,?_⟩
  rcases gap with cut|cap
  · have h := lower den cut bottom
    rw [Nat.add_mul] at h
    exact Nat.lt_of_lt_of_le h (Nat.add_le_add_left (Nat.le_max_left _ _) _)
  · have pos := (IndexedSwap.receipt_bounds p.book _ _).2 f hit
    have live : 0 < output p f * r.priceDen :=
      Nat.mul_pos (Nat.mul_pos pos.2.1 (SwapArithmetic.ticks p.cfg).2) r.price.2
    have small : (deposit p.book f - inputTick p.cfg) * r.priceNum <
        output p f * r.priceDen := by
      rw [Nat.sub_mul]
      change deposit p.book f * r.priceNum <
        output p f * r.priceDen + inputTick p.cfg * r.priceNum at cap
      omega
    have h := lower den small bottom
    rw [Nat.sub_mul] at h
    have le := Nat.le_max_right (outputTick p.cfg * b) (inputTick p.cfg * a)
    omega

/-- One rational lower rate a/b and upper rate u/v for the entire trade.
The price comparison uses the actual reserve deposit after fees. The
lower bound loses at most the larger of the two tick values per fill. -/
def Envelope (p : Pool) (amount paid a b u v : Nat) :=
  paid * v ≤ deposits p amount * u ∧
  deposits p amount * a < paid * b +
    count p amount * max (outputTick p.cfg * b) (inputTick p.cfg * a)

private theorem addFills (p : Pool) (fs : List Fill) {a b u v slack : Nat}
    (each : ∀ f ∈ fs,
      output p f * v ≤ deposit p.book f * u ∧
      deposit p.book f * a < output p f * b + slack) :
    (fs.map (output p)).sum * v ≤ (fs.map (deposit p.book)).sum * u ∧
    (fs.map (deposit p.book)).sum * a + fs.length ≤
      (fs.map (output p)).sum * b + fs.length * slack := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have head := each f List.mem_cons_self
    have tail := ih fun g h => each g (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,List.sum_cons,Nat.add_mul,List.length_cons,Nat.succ_mul]
    omega

theorem size (report : Report p amount minimum used paid full) :
    0 < count p amount ∧ count p amount ≤ 64 := by
  have cap := report.capacity
  rw [report.records,List.length_map] at cap
  refine ⟨?_,cap⟩
  have pos := report.output.1
  rw [← report.paidOut,(SwapExecution.totals report.records report.updates).2.1] at pos
  unfold count
  cases h : fills p amount with
  | nil => simp [h] at pos
  | cons => simp

theorem aggregate (report : Report p amount minimum used paid full) {a b u v : Nat}
    (den : 0 < b)
    (bottom : ∀ f ∈ fills p amount,
      a * (p.book f.key).rate.priceDen ≤ (p.book f.key).rate.priceNum * b)
    (top : ∀ f ∈ fills p amount,
      (p.book f.key).rate.priceNum * v ≤ u * (p.book f.key).rate.priceDen) :
    Envelope p amount paid a b u v := by
  have sum := addFills p (fills p amount)
    fun f mem => marginal mem den (bottom f mem) (top f mem)
  obtain ⟨dep,out,_⟩ := SwapExecution.totals report.records report.updates
  have scaled (fs : List Fill) :
      (fs.map (output p)).sum = (fs.map Fill.out).sum * outputTick p.cfg := by
    induction fs with
    | nil => simp
    | cons f fs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,Nat.add_mul]; rfl
  rw [scaled,← out,report.paidOut,← dep] at sum
  exact ⟨sum.1,Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (size report).1) sum.2⟩

/-- Price limits use a common positive scale. For quote input the
inverse conversion reverses which endpoint bounds the payout. -/
def Band (p : Pool) (amount paid lo hi scale : Nat) :=
  if p.cfg.baseInput then
    Envelope p amount paid lo (unit * scale) hi (unit * scale)
  else
    Envelope p amount paid (unit * scale) hi (unit * scale) lo

theorem prices (report : Report p amount minimum used paid full)
    {lo hi scale : Nat} (pos : 0 < scale)
    (within : ∀ f ∈ fills p amount, lo ≤ (p.read f.key).price * scale ∧
      (p.read f.key).price * scale ≤ hi) :
    Band p amount paid lo hi scale := by
  have bound (f : Fill) (h : f ∈ fills p amount) :
      lo * unit ≤ (p.read f.key).price * (unit * scale) ∧
      (p.read f.key).price * (unit * scale) ≤ hi * unit := by
    rw [Nat.mul_comm unit scale,← Nat.mul_assoc]
    exact ⟨Nat.mul_le_mul_right unit (within f h).1,Nat.mul_le_mul_right unit (within f h).2⟩
  unfold Band
  split
  · rename_i side
    refine aggregate report (Nat.mul_pos (by decide : 0 < unit) pos) ?_ ?_
    · intro f h
      simpa only [Pool.book,Function.comp_apply,SwapArithmetic.bin,rate,side,ite_true]
        using (bound f h).1
    · intro f h
      simpa only [Pool.book,Function.comp_apply,SwapArithmetic.bin,rate,side,ite_true]
        using (bound f h).2
  · rename_i side
    have high : 0 < hi := by
      obtain ⟨f,hit⟩ := List.exists_mem_of_length_pos (size report).1
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (p.read f.key).positive pos) (within f hit).2
    refine aggregate report high ?_ ?_
    · intro f h
      simp only [Pool.book,Function.comp_apply,SwapArithmetic.bin,rate,side,Bool.false_eq_true,ite_false]
      rw [Nat.mul_comm _ (p.read f.key).price,Nat.mul_comm unit hi]
      exact (bound f h).2
    · intro f h
      simp only [Pool.book,Function.comp_apply,SwapArithmetic.bin,rate,side,Bool.false_eq_true,ite_false]
      rw [Nat.mul_comm unit lo,Nat.mul_comm _ (p.read f.key).price]
      exact (bound f h).1

def low (p : Pool) := max 10000 (p.start * (10000 - p.impactCap))

def high (p : Pool) := p.start * (10000 + p.impactCap)

/-- With an enabled impact cap, the start price determines an envelope
without any price monotonicity assumption on the visited bins. -/
theorem impact (report : Report p amount minimum used paid full) (enabled : p.impactCap ≠ 0) :
    Band p amount paid (low p) (high p) 10000 := by
  apply prices report (by decide)
  intro f hit
  have cap := (report.updates f hit).2.2.2.1.resolve_left enabled
  have pos := (p.read f.key).positive
  rw [SwapExecution.difference,Nat.mul_comm p.impactCap] at cap
  rw [low,high,Nat.mul_sub,Nat.mul_add]
  omega

structure Bounds (p : Pool) (amount used paid : Nat) : Prop where
  fillsCount : 0 < count p amount ∧ count p amount ≤ 64
  split : deposits p amount + fees p amount = used
  positive : 0 < deposits p amount
  bins : ∀ f ∈ fills p amount, Exact p f ∧ Rounding p f ∧
    charge p.book f = Pricing.up (gross p f * p.cfg.fee) 1000000
  charges : let once := Pricing.up (used * p.cfg.fee) 1000000
    once ≤ fees p amount ∧ fees p amount < once + count p amount ∧
      (fees p amount = 0 ↔ p.cfg.fee = 0)
  range : ∀ {lo hi scale : Nat}, 0 < scale →
    (∀ f ∈ fills p amount, lo ≤ (p.read f.key).price * scale ∧ (p.read f.key).price * scale ≤ hi) →
    Band p amount paid lo hi scale
  capped : p.impactCap ≠ 0 → Band p amount paid (low p) (high p) 10000

theorem bounds (report : Report p amount minimum used paid full) :
    Bounds p amount used paid := by
  refine ⟨size report,report.split,?_,fun f hit => ⟨exactFill hit,rounding hit,fee p f⟩,
    totalFees report,fun pos h => prices report pos h,impact report⟩
  obtain ⟨f,hit⟩ := List.exists_mem_of_length_pos (size report).1
  have payment : 0 < output p f := (report.updates f hit).2.2.1
  have le := (rounding hit).1
  have worth := Nat.lt_of_lt_of_le (Nat.mul_pos payment (p.book f.key).rate.price.2) le
  have pos : 0 < deposit p.book f := Nat.pos_of_mul_pos_right worth
  rw [(SwapExecution.totals report.records report.updates).1]
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp hit
  rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem executed (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : execute p amount minimum full = some (used,paid)) :
    Bounds p amount used paid :=
  bounds (SwapExecution.execution valid ok)

end SoraSwap.DlmmExecutionBounds
