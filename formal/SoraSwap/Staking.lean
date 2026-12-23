import SoraSwap.Pricing

/-!
Arithmetic and successful transitions for farms/farm.ko and operators/registry.ko.
Amounts and decimal carry are in units of 10⁻²⁸. Assume representable intermediate
products and indices, positive asset ticks, authenticated callers, successful
lookups and atomic exact ledger transfers to distinct accounts. Custody denotes
allocated principal or fees, excluding unrelated balances. The aggregate farm
entitlement theorem applies to a fixed cohort from a clean index checkpoint.
A stake change resets the position's debt at the current fractional index.
Cohorts.lean gives a conditional bound across such changes.
-/
namespace SoraSwap.Staking.Farm

def scale : Nat := 1000000000

structure Index where
  value : Nat
  remainder : Nat
  basis : Nat

/-- The basis stays fixed during stake changes. Zero carry gives zero share,
    including initialization with basis zero. -/
def share (i : Index) (stake : Nat) := i.remainder * stake / i.basis

def advance (i : Index) (total emitted : Nat) : Index :=
  if emitted = 0 then i else
    let scaled := emitted * scale + share i total
    ⟨i.value + scaled / total, scaled % total, total⟩

structure Farm where
  slot : Nat
  budget : Nat
  index : Index

def emission (s : Farm) (next rate total : Nat) :=
  if total = 0 then 0 else min (rate * (next - s.slot)) s.budget

/-- A zero top-up gives sync_slot_impl. fund_rewards adds its top-up only
    after syncing with the previous budget. Successful calls require next ≥ slot. -/
def sync (s : Farm) (next rate total topUp : Nat) : Farm :=
  let paid := emission s next rate total
  ⟨next, s.budget - paid + topUp, advance s.index total paid⟩

theorem budget (s : Farm) (next rate total topUp : Nat) (forward : s.slot ≤ next) :
    let paid := emission s next rate total
    let t := sync s next rate total topUp
    t.budget + paid = s.budget + topUp ∧ paid ≤ s.budget ∧
    paid ≤ rate * (next - s.slot) ∧ s.slot ≤ t.slot ∧
    (next = s.slot ∨ total = 0 → paid = 0 ∧ t.index = s.index) := by
  by_cases empty : total = 0
  · simp [emission, sync, empty, advance, forward]
  · simp only [emission, sync, empty, ite_false]
    refine ⟨by omega, Nat.min_le_right _ _, Nat.min_le_left _ _, forward, ?_⟩
    rintro (rfl | impossible)
    · simp [advance]
    · contradiction

theorem carry_bound (i : Index) (total emitted : Nat) (positive : 0 < total) (paid : 0 < emitted) :
    let t := advance i total emitted
    t.remainder < total ∧ t.basis = total ∧
    total * (t.value - i.value) + t.remainder = emitted * scale + share i total := by
  simp [advance, Nat.ne_of_gt paid, Nat.mod_lt _ positive, Nat.div_add_mod]

structure Position where
  stake : Nat
  debt : Nat
  carryDebt : Nat
  accrued : Nat
  claimed : Nat

/-- Truncating subtraction models the earned > 0 branch. -/
def earned (i : Index) (p : Position) :=
  (p.stake * (i.value - p.debt) + share i p.stake - p.carryDebt) / scale

def reset (i : Index) (p : Position) (stake : Nat) : Position :=
  { p with stake, debt := i.value, carryDebt := share i stake }

def accrue (i : Index) (total : Nat) (p : Position) : Index × Position :=
  let next := if p.stake > 0 ∧ p.stake = total ∧ (i.remainder > 0 ∨ p.carryDebt > 0)
    then { i with remainder := 0, basis := 0 } else i
  (next, reset next { p with accrued := p.accrued + earned i p } p.stake)

theorem checkpoint (i : Index) (total : Nat) (p : Position) :
    let (next, t) := accrue i total p
    t.accrued = p.accrued + earned i p ∧ earned next t = 0 ∧ t.claimed = p.claimed := by
  simp [accrue, reset, earned]

/-- Stake and unstake both sync and accrue before resizing. Other positions'
    combined principal is unchanged. Neither action earns past emissions. -/
theorem resize (i : Index) (total : Nat) (p : Position) (bound : p.stake ≤ total)
    (q : Nat) (positive : 0 < q) :
    let (next, t) := accrue i total p
    let more := reset next t (p.stake + q)
    let less := reset next t (p.stake - q)
    total + q - more.stake = total - p.stake ∧ earned next more = 0 ∧
    more.stake > p.stake ∧ more.accrued = p.accrued + earned i p ∧
    (q ≤ p.stake → total - q - less.stake = total - p.stake ∧ earned next less = 0 ∧
      less.stake + q = p.stake ∧ less.accrued = p.accrued + earned i p) := by
  simp [accrue, reset, earned]
  omega

def claim (p : Position) (tick : Nat) : Position :=
  let amount := Pricing.down p.accrued 1 tick
  { p with accrued := p.accrued - amount, claimed := p.claimed + amount }

/-- Applied to the post-accrual record. The contract rejects a zero payment. -/
theorem claim_exact (p : Position) (tick : Nat) (positive : 0 < tick) :
    let t := claim p tick
    t.accrued + t.claimed = p.accrued + p.claimed ∧
    tick ∣ (t.claimed - p.claimed) ∧ t.accrued < tick ∧ Pricing.down t.accrued 1 tick = 0 := by
  obtain ⟨le, lt, aligned⟩ := Pricing.floor_spec p.accrued 1 tick (by decide) positive
  simp only [Nat.mul_one] at le lt
  simp only [claim, Nat.add_sub_cancel_left]
  have remainder : p.accrued - Pricing.down p.accrued 1 tick < tick := by omega
  refine ⟨by omega, aligned, remainder, ?_⟩
  rw [Pricing.down, Nat.mul_one, Nat.div_eq_of_lt remainder, Nat.zero_mul]

/-- Telescoping index equation for any number of syncs with fixed total stake
    after an initial zero remainder. start is the index at that checkpoint. -/
def Tracks (i : Index) (start total emitted : Nat) :=
  start ≤ i.value ∧ (i.remainder = 0 ∨ i.basis = total) ∧
  total * (i.value - start) + i.remainder = emitted * scale

theorem tracks_start (start total : Nat) : Tracks ⟨start, 0, 0⟩ start total 0 := by
  simp [Tracks]

theorem tracks_advance {i : Index} {start total emitted : Nat} (h : Tracks i start total emitted)
    (positive : 0 < total) (q : Nat) : Tracks (advance i total q) start total (emitted + q) := by
  by_cases zero : q = 0
  · simpa [zero, advance] using h
  obtain ⟨le, basis, eq⟩ := h
  have carry : share i total = i.remainder := by
    rcases basis with hz | hb
    · simp [share, hz]
    · simp [share, hb, Nat.mul_div_cancel _ positive]
  have mono : i.value ≤ (advance i total q).value := by simp [advance, zero]
  obtain ⟨_, next, step⟩ := carry_bound i total q positive (Nat.pos_of_ne_zero zero)
  refine ⟨Nat.le_trans le mono, Or.inr next, ?_⟩
  rw [show (advance i total q).value - start =
      (i.value - start) + ((advance i total q).value - i.value) by omega,
    Nat.mul_add, Nat.add_mul]
  rw [carry] at step
  omega

theorem tracks_sync {s : Farm} {start total emitted : Nat}
    (h : Tracks s.index start total emitted) (positive : 0 < total) (next rate topUp : Nat) :
    Tracks (sync s next rate total topUp).index start total
      (emitted + emission s next rate total) :=
  tracks_advance h positive _

/-- An unchanged stake checkpointed at start with no fractional debt receives
    exactly its pro-rata floor, including the index remainder. -/
theorem entitlement {i : Index} {start total emitted : Nat} (h : Tracks i start total emitted)
    (positive : 0 < total) (q : Nat) :
    earned i ⟨q, start, 0, 0, 0⟩ = emitted * q / total := by
  obtain ⟨_, basis, eq⟩ := h
  have carry : share i q = i.remainder * q / total := by
    rcases basis with hz | hb <;> simp_all [share]
  have scaled := congrArg (· * q) eq
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (i.value - start) q,
    Nat.mul_right_comm emitted scale q] at scaled
  have divide := congrArg (· / total) scaled
  simp only [Nat.mul_add_div positive] at divide
  simp only [earned, Nat.sub_zero, carry, divide, Nat.div_div_eq_div_mul]
  exact Nat.mul_div_mul_right _ _ (by decide : 0 < scale)

theorem cohort_bound {i : Index} {start total emitted : Nat} (h : Tracks i start total emitted)
    (positive : 0 < total) (stakes : List Nat) (all : stakes.sum = total) :
    (stakes.map fun q => earned i ⟨q, start, 0, 0, 0⟩).sum ≤ emitted := by
  have bound (xs : List Nat) :
      (xs.map fun q => emitted * q / total).sum * total ≤ emitted * xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih
  have le := bound stakes
  rw [all] at le
  simpa only [entitlement h positive] using Nat.le_of_mul_le_mul_right le positive

end SoraSwap.Staking.Farm

namespace SoraSwap.Staking.Operator

/-- One registered service. healthy denotes health_bps ≥ 5000 after the
    heartbeat's slot and range checks. The two custody allocations allow
    unrelated assets, accounts or a shared vault with separate allocations. -/
structure Config where
  owner : Nat
  minimum : Nat
  tick : Nat
  positive : 0 < minimum
  precision : 0 < tick

structure State where
  bonded : Nat
  pending : Nat
  due : Nat
  fees : Nat
  bondCash : Nat
  feeCash : Nat
  healthy : Bool
  jailed : Bool

def initial : State := ⟨0, 0, 0, 0, 0, 0, true, true⟩

def Sound (c : Config) (s : State) :=
  s.bondCash = s.bonded + s.pending ∧ c.tick ∣ s.pending ∧ s.feeCash = s.fees ∧
  (s.jailed = false ↔ c.minimum ≤ s.bonded ∧ s.healthy)

inductive Event where
  | bond (caller amount : Nat)
  | request (caller slot amount : Nat)
  | withdraw (caller slot amount : Nat)
  | heartbeat (caller : Nat)
  | accrue (amount : Nat)
  | claim (caller amount : Nat)

inductive Step (c : Config) (s : State) : Event → State → Prop where
  | bond (q : Nat) (positive : 0 < q) :
      Step c s (.bond c.owner q)
        { s with
          bonded := s.bonded + q
          bondCash := s.bondCash + q
          jailed := if c.minimum ≤ s.bonded + q ∧ s.healthy then false else s.jailed }
  | request (slot q : Nat) (setting : Option Nat) (positive : 0 < q) (enough : q ≤ s.bonded)
      (exactAmount : c.tick ∣ q)
      (delay : 1 ≤ setting.getD 7200 ∧ setting.getD 7200 ≤ 1000000) :
      Step c s (.request c.owner slot q)
        { s with
          bonded := s.bonded - q
          pending := s.pending + q
          due := slot + setting.getD 7200
          jailed := if s.bonded - q < c.minimum then true else s.jailed }
  | withdraw (slot : Nat) (positive : 0 < s.pending) (mature : s.due ≤ slot) :
      Step c s (.withdraw c.owner slot s.pending)
        { s with pending := 0, bondCash := s.bondCash - s.pending }
  | heartbeat (healthy : Bool) (minimum : c.minimum ≤ s.bonded) :
      Step c s (.heartbeat c.owner) { s with healthy, jailed := !healthy }
  | accrue (q : Nat) (positive : 0 < q) :
      Step c s (.accrue q) { s with fees := s.fees + q, feeCash := s.feeCash + q }
  | claim (available : s.jailed = false) (positive : 0 < s.fees) :
      Step c s (.claim c.owner s.fees) { s with fees := 0, feeCash := s.feeCash - s.fees }

variable {c : Config} {s t : State} {e : Event} {caller slot q : Nat}

theorem registered (c : Config) : Sound c initial := by
  simp [Sound, initial, Nat.ne_of_gt c.positive]

theorem preserves (hs : Sound c s) (h : Step c s e t) : Sound c t := by
  obtain ⟨cash, aligned, fees, eligible⟩ := hs
  cases h with
  | bond =>
    refine ⟨by simp only; omega, aligned, fees, ?_⟩
    simp only
    split <;> grind
  | request _ _ _ _ _ exactAmount _ =>
    refine ⟨by simp only; omega, Nat.dvd_add aligned exactAmount, fees, ?_⟩
    simp only
    split <;> grind
  | withdraw => exact ⟨by simp [cash], by simp, fees, eligible⟩
  | heartbeat _ minimum => exact ⟨cash, aligned, fees, by simp [minimum]⟩
  | accrue => exact ⟨cash, aligned, by simp [fees], eligible⟩
  | claim => exact ⟨cash, aligned, by simp [fees], eligible⟩

/-- A later request resets the deadline for the entire pending amount.
    Its delay may differ from that of the earlier request. -/
theorem unbond (h : Step c s (.request caller slot q) t) :
    caller = c.owner ∧ 0 < q ∧ c.tick ∣ q ∧ t.bonded + q = s.bonded ∧
    t.pending = s.pending + q ∧ t.bondCash = s.bondCash ∧
    slot < t.due ∧ t.due ≤ slot + 1000000 ∧ (t.bonded < c.minimum → t.jailed) := by
  cases h with
  | request _ _ _ pos enough aligned delay =>
    refine ⟨rfl, pos, aligned, Nat.sub_add_cancel enough, rfl, rfl, ?_, ?_, ?_⟩
    · simp only; omega
    · simp only; omega
    · intro below; simp [below]

theorem withdrawal (hs : Sound c s) (h : Step c s (.withdraw caller slot q) t) :
    caller = c.owner ∧ s.due ≤ slot ∧ 0 < q ∧ q = s.pending ∧ c.tick ∣ q ∧
    t.pending = 0 ∧ t.bondCash + q = s.bondCash ∧
    ∀ a atSlot amount next, ¬ Step c t (.withdraw a atSlot amount) next := by
  cases h with
  | withdraw _ pos mature =>
    refine ⟨rfl, mature, pos, rfl, hs.2.1, rfl, ?_, ?_⟩
    · simp [hs.1]
    · intro a atSlot amount next again
      cases again with
      | withdraw _ pos _ => simp at pos

theorem fee_claim (hs : Sound c s) (h : Step c s (.claim caller q) t) :
    caller = c.owner ∧ c.minimum ≤ s.bonded ∧ s.healthy ∧
    q = s.fees ∧ 0 < q ∧ t.fees = 0 ∧ t.feeCash + q = s.feeCash := by
  cases h with
  | claim available pos =>
    obtain ⟨enough, healthy⟩ := hs.2.2.2.mp available
    exact ⟨rfl, enough, healthy, rfl, pos, rfl, by simp [hs.2.2.1]⟩

end SoraSwap.Staking.Operator
