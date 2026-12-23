import SoraSwap.Cohorts

/-!
Reward reserve and principal across farm stake changes. Amounts and arithmetic
use the conventions of Staking.Farm. The gap between a rounded aggregate carry
and the sum of rounded individual carries is tracked explicitly. Moving the
index pays for the new gap from the old one. Only an actual resize can
introduce an extra scaled unit, independent of the number of syncs and slots.
-/

namespace SoraSwap.FarmLedger
open Staking.Farm Cohorts

def gap (i : Index) (ps : Book) := share i (total ps) - fractions i ps

theorem gap_exact (i : Index) (ps : Book) :
    fractions i ps + gap i ps = share i (total ps) :=
  Nat.add_sub_of_le (fraction_gap i ps).1

def liability (i : Index) (ps : Book) := assets i ps + gap i ps

theorem reindex (i : Index) (ps : Book) (e : Nat) (active : 0 < total ps)
    (positive : 0 < e) :
    liability (advance i (total ps) e) ps ≤ liability i ps + e * scale := by
  let j := advance i (total ps) e
  obtain ⟨_, basis, balance⟩ := carry_bound i (total ps) e active positive
  have fresh : share j (total ps) = j.remainder := by
    unfold share
    rw [basis, Nat.mul_div_cancel _ active]
  have before := gap_exact i ps
  have after := gap_exact j ps
  have growth := positions_growth i (total ps) e active positive ps
  unfold liability
  dsimp only [j] at *
  omega

def required (s : Farm) (ps : Book) := s.budget * scale + liability s.index ps

theorem sync_bound (s : Farm) (ps : Book) (next rate topUp : Nat) (forward : s.slot ≤ next) :
    required (sync s next rate (total ps) topUp) ps ≤ required s ps + topUp * scale := by
  obtain ⟨balance, _, _, _, _⟩ := budget s next rate (total ps) topUp forward
  have eq := congrArg (· * scale) balance
  simp only [Nat.add_mul] at eq
  unfold required
  have limit : liability (sync s next rate (total ps) topUp).index ps ≤
      liability s.index ps + emission s next rate (total ps) * scale := by
    by_cases none : emission s next rate (total ps) = 0
    · simp [sync, none, advance]
    have active : 0 < total ps := by
      apply Nat.pos_of_ne_zero
      intro empty
      simp [emission, empty] at none
    exact reindex s.index ps _ active (Nat.pos_of_ne_zero none)
  omega

/-- Adding one stake to the rest changes the combined floor by at most
    one more unit than adding its individual floor. -/
theorem split_share (i : Index) (a b : Nat) :
    share i a + share i b ≤ share i (a + b) ∧
    share i (a + b) ≤ share i a + share i b + 1 := by
  by_cases zero : i.basis = 0
  · simp [share, zero]
  simp only [share, Nat.mul_add, Nat.add_div (Nat.pos_of_ne_zero zero)]
  split <;> omega

theorem gap_resize (i : Index) (l r : Book) (p t : Position) :
    gap i (l ++ t :: r) ≤ gap i (l ++ p :: r) + (if t.stake = p.stake then 0 else 1) := by
  have form (x : Position) :
      gap i (l ++ x :: r) =
        share i (total (l ++ r) + x.stake) - (fractions i (l ++ r) + share i x.stake) := by
    simp only [gap, total, fractions, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, Nat.add_comm, Nat.add_left_comm]
  rw [form, form]
  split
  · rename_i same
    simp [same]
  · have before := (split_share i (total (l ++ r)) p.stake).1
    have after := (split_share i (total (l ++ r)) t.stake).2
    omega

theorem gap_checkpoint (i : Index) (n : Nat) (l r : Book) (p : Position) (q : Nat) :
    gap (accrue i n p).1 (l ++ updated i n p q :: r) ≤
      gap i (l ++ p :: r) + (if q = p.stake then 0 else 1) := by
  let t := updated i n p q
  have change := gap_resize i l r p t
  change gap (accrue i n p).1 (l ++ t :: r) ≤ _
  simp only [accrue]
  split
  · simp [gap, share]
  · exact change

/-- Totals of admitted principal and reward movements. Stake and
    distributed are the two corresponding contract counters. -/
structure Totals where
  stake : Nat
  deposited : Nat
  returned : Nat
  funded : Nat
  distributed : Nat
  resizes : Nat

def move (a : Totals) (before after : Nat) : Totals :=
  { a with
    stake := a.stake + (after - before) - (before - after)
    deposited := a.deposited + (after - before)
    returned := a.returned + (before - after)
    resizes := a.resizes + (if after = before then 0 else 1) }

namespace Updates

def addOwned (owned amount : Nat) := owned + amount
def addTotal (staked amount : Nat) := staked + amount
def takeOwned (owned amount : Nat) := owned - amount
def takeTotal (staked amount : Nat) := staked - amount
def spend (budget emitted : Nat) := budget - emitted
def fund (budget amount : Nat) := budget + amount
def remaining (accrued reward : Nat) := accrued - reward
def distribute (distributed reward : Nat) := distributed + reward
def collect (claimed reward : Nat) := claimed + reward
def rewardScale : Nat := 1000000000
def debtDelta (index debt : Int) := index - debt
def netCredit (indexed share debt : Int) := indexed + share - debt
def period (height slot : Nat) := height - slot
def scaledAmount (amount carry : Nat) := amount * rewardScale + carry
def leftover (scaled delta total : Nat) := scaled - (delta * total)
def addIndex (index delta : Nat) := index + delta

end Updates

open Updates

/-- The extracted stake and unstake assignments agree with the two
    directions of the checkpoint update, including the transfer amount. -/
theorem projected_stake (a : Totals) (p : Position) (amount : Nat) :
    let more := move a p.stake (addOwned p.stake amount)
    let less := move a p.stake (takeOwned p.stake amount)
    more.stake = addTotal a.stake amount ∧ more.deposited = a.deposited + amount ∧
    more.returned = a.returned ∧ (amount ≤ p.stake →
      less.stake = takeTotal a.stake amount ∧ less.returned = a.returned + amount ∧
      less.deposited = a.deposited) := by
  simp only [move, addOwned, addTotal, takeOwned, takeTotal]
  omega

theorem projected_budget (s : Farm) (next rate n amount : Nat) :
    (sync s next rate n amount).budget =
      fund (spend s.budget (emission s next rate n)) amount := rfl

theorem projected_claim (a : Totals) (p : Position) (tick : Nat) :
    let reward := Pricing.down p.accrued 1 tick
    (claim p tick).accrued = remaining p.accrued reward ∧
    (claim p tick).claimed = collect p.claimed reward ∧
    distribute a.distributed reward = a.distributed + reward :=
  ⟨rfl, rfl, rfl⟩

def fresh (i : Index) : Position := ⟨0, i.value, 0, 0, 0⟩

/-- A successful call decomposes into these steps. The model permits extra
    checkpoints and partial sequences. Registering a slot records zero stake and
    the current integer index. Its first resize sets both debts.
    A claim checkpoints with the same stake before paying the rounded amount.
    The quantum divides every admitted top-up and payout tick. Use 1
    to permit arbitrary precision or the fixed asset tick when known. -/
inductive History (quantum : Nat) : Farm → Book → Totals → Prop
  | start (slot : Nat) : History quantum ⟨slot, 0, ⟨0, 0, 0⟩⟩ [] ⟨0, 0, 0, 0, 0, 0⟩
  | register {s ps a} (past : History quantum s ps a) : History quantum s (fresh s.index :: ps) a
  | advanceSlot {s ps a} (past : History quantum s ps a) (next rate topUp : Nat)
      (forward : s.slot ≤ next) (funding : quantum ∣ topUp) :
      History quantum (sync s next rate a.stake topUp) ps {a with funded := a.funded + topUp}
  | checkpoint {s a} (l r : Book) (p : Position) (q : Nat)
      (past : History quantum s (l ++ p :: r) a) :
      History quantum {s with index := (accrue s.index a.stake p).1}
        (l ++ updated s.index a.stake p q :: r) (move a p.stake q)
  | pay {s a} (l r : Book) (p : Position) (tick : Nat) (unit : 0 < tick) (precision : quantum ∣ tick)
      (past : History quantum s (l ++ p :: r) a) :
      History quantum s (l ++ claim p tick :: r)
        {a with distributed := distribute a.distributed (Pricing.down p.accrued 1 tick)}

def paid (ps : Book) := (ps.map Position.claimed).sum

def unpaid (i : Index) (ps : Book) :=
  (ps.map fun p => p.accrued + earned i p).sum

structure Valid (s : Farm) (ps : Book) (a : Totals) : Prop where
  stake : a.stake = total ps
  custody : a.stake + a.returned = a.deposited
  distributions : a.distributed = paid ps
  reserve : required s ps ≤ a.funded * scale + a.resizes

variable {quantum : Nat} {s : Farm} {ps : Book} {a : Totals}

theorem valid (h : History quantum s ps a) : Valid s ps a := by
  induction h with
  | start slot =>
    constructor <;> simp [required, liability, assets, gap, total, share, paid]
  | register past ih =>
    rcases ih with ⟨h₁,h₂,h₃,h₄⟩
    refine ⟨?_, h₂, ?_, ?_⟩
    · simpa [total, fresh] using h₁
    · simpa [paid, fresh] using h₃
    · simpa [required, liability, assets, value, pending, gap, total, fractions, fresh, share]
        using h₄
  | @advanceSlot s ps a past next rate topUp forward funding ih =>
    refine ⟨ih.stake, ih.custody, ih.distributions, ?_⟩
    have old := ih.reserve
    have update := sync_bound s ps next rate topUp forward
    simp only [ih.stake, Nat.add_mul]
    omega
  | @checkpoint s a l r p q past ih =>
    rcases ih with ⟨sum, net, dist, reserve⟩
    have old := checkpoint_bound s.index a.stake p q l r
    have delta := gap_checkpoint s.index a.stake l r p q
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at sum
    constructor
    · simp [move, total, updated, reset]
      omega
    · simp only [move]
      omega
    · simpa [paid, move, updated, accrue, reset] using dist
    · simp only [move, required, liability] at reserve ⊢
      omega
  | @pay s a l r p tick unit precision past ih =>
    rcases ih with ⟨sum, net, dist, reserve⟩
    constructor
    · simpa [total, claim] using sum
    · exact net
    · simp [paid, claim, distribute] at dist ⊢
      omega
    · simp only [required, liability, claim_bound _ _ _ unit]
      simpa [required, liability, gap, total, fractions, claim] using reserve

/-- The signed differences in the source are taken from a nondecreasing
    index. Carry division on a nonzero remainder has a positive denominator.
    In particular a zero stake cannot retain positive carry debt. -/
theorem index_invariants (h : History quantum s ps a) :
    (s.index.remainder = 0 ∨ s.index.remainder < s.index.basis) ∧
    ∀ p ∈ ps, p.debt ≤ s.index.value ∧ (p.stake = 0 → p.carryDebt = 0) := by
  induction h with
  | start => simp
  | register past ih =>
    refine ⟨ih.1, ?_⟩
    simpa [fresh] using ih.2
  | @advanceSlot s ps a past next rate topUp forward funding ih =>
    let e := emission s next rate a.stake
    have growth : s.index.value ≤ (advance s.index a.stake e).value := by
      unfold advance
      split <;> simp
    refine ⟨?_, fun p member => ⟨Nat.le_trans (ih.2 p member).1 growth, (ih.2 p member).2⟩⟩
    by_cases zero : e = 0
    · change (advance s.index a.stake e).remainder = 0 ∨
        (advance s.index a.stake e).remainder < (advance s.index a.stake e).basis
      simpa [advance, zero] using ih.1
    · have active : 0 < a.stake := by
        apply Nat.pos_of_ne_zero
        intro empty
        simp [e, emission, empty] at zero
      obtain ⟨lt, eq, _⟩ := carry_bound s.index a.stake e active (Nat.pos_of_ne_zero zero)
      exact Or.inr (eq.symm ▸ lt)
  | @checkpoint s a l r p q past ih =>
    have level : (accrue s.index a.stake p).1.value = s.index.value := by
      unfold accrue
      split <;> rfl
    constructor
    · simp only [accrue]
      split
      · exact Or.inl rfl
      · exact ih.1
    · intro t mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with left | same | right
      · rw [show ({s with index := (accrue s.index a.stake p).1} : Farm).index.value =
          s.index.value from level]
        exact ih.2 t (List.mem_append_left _ left)
      · subst t
        simp [updated, reset, share]
        intro zero
        simp [zero]
        omega
      · rw [show ({s with index := (accrue s.index a.stake p).1} : Farm).index.value =
          s.index.value from level]
        exact ih.2 t (List.mem_append_right _ (List.mem_cons_of_mem p right))
  | pay l r p tick unit precision past ih =>
    refine ⟨ih.1, fun t mem => ?_⟩
    simp only [List.mem_append, List.mem_cons] at mem
    rcases mem with left | same | right
    · exact ih.2 t (List.mem_append_left _ left)
    · subst t
      exact ih.2 p (List.mem_append_right _ List.mem_cons_self)
    · exact ih.2 t (List.mem_append_right _ (List.mem_cons_of_mem p right))

theorem whole (i : Index) (ps : Book) :
    (paid ps + unpaid i ps) * scale ≤ assets i ps := by
  induction ps with
  | nil => simp [paid, unpaid, assets]
  | cons p ps ih =>
    have floor : earned i p * scale ≤ pending i p :=
      Nat.div_mul_le_self (pending i p) scale
    simp only [paid, unpaid, assets, List.map_cons, List.sum_cons, value, Nat.add_mul] at *
    omega

/-- The reserve includes rewards already paid, unpaid accrued and earned
    amounts, and all budget still available for future emissions. -/
theorem rewards (h : History quantum s ps a) :
    a.distributed + unpaid s.index ps + s.budget ≤ a.funded + a.resizes / scale := by
  have v := valid h
  rw [v.distributions]
  have bound := v.reserve
  have cash := whole s.index ps
  unfold required liability at bound
  unfold scale at *
  omega

theorem covered (h : History quantum s ps a) (small : a.resizes < scale) :
    a.stake = total ps ∧ a.stake + a.returned = a.deposited ∧
    a.distributed = paid ps ∧ a.distributed + unpaid s.index ps + s.budget ≤ a.funded := by
  have v := valid h
  refine ⟨v.stake, v.custody, v.distributions, ?_⟩
  simpa [Nat.div_eq_of_lt small] using rewards h

theorem aligned (h : History quantum s ps a) :
    quantum ∣ a.funded ∧ quantum ∣ a.distributed := by
  induction h with
  | start => exact ⟨Nat.dvd_zero _, Nat.dvd_zero _⟩
  | register past ih => exact ih
  | advanceSlot past next rate topUp forward funding ih =>
    exact ⟨Nat.dvd_add ih.1 funding, ih.2⟩
  | checkpoint l r p q past ih => exact ih
  | pay l r p tick unit precision past ih =>
    have exactPay : tick ∣ Pricing.down p.accrued 1 tick :=
      (Pricing.floor_spec p.accrued 1 tick (by decide) unit).2.2
    exact ⟨ih.1, Nat.dvd_add ih.2 (Nat.dvd_trans precision exactPay)⟩

/-- Paid rewards advance in whole asset ticks. An excess payment would
    require at least one entire tick of accumulated rounding allowance.
    Stake principal is therefore still covered even when the stake and
    reward tokens coincide, under exact treasury receipts and disbursements. -/
theorem cash_covered (h : History quantum s ps a) (bound : a.resizes < quantum * scale) :
    a.distributed ≤ a.funded ∧
    a.stake + a.returned + a.distributed ≤ a.deposited + a.funded := by
  have slack := (Nat.div_lt_iff_lt_mul (show 0 < scale by decide)).mpr bound
  have maxPaid := rewards h
  have ok : a.distributed ≤ a.funded := by
    by_cases safe : a.distributed ≤ a.funded
    · exact safe
    obtain ⟨funded, sent⟩ := aligned h
    have alignedDiff := Nat.dvd_sub sent funded
    have low := Nat.le_of_dvd (show 0 < a.distributed - a.funded by omega) alignedDiff
    omega
  exact ⟨ok, by rw [(valid h).custody]; exact Nat.add_le_add_left ok _⟩

end SoraSwap.FarmLedger
