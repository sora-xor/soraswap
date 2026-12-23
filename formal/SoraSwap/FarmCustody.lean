/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmLedger
import SoraSwap.Ledger

/-!
Connect the farm's reward and stake accounting to actual admitted transfers
in the principal ledger. Positions are identified by their slot from the end
of the list. New registrations prepend, even when the same account owns
several positions. See FARM.md for the source and host assumptions.
-/
namespace SoraSwap.FarmCustody

open Staking.Farm Cohorts
open FarmLedger (Totals fresh move)
open Ledger (Asset State Admit step)

variable {n : Nat}

structure Venue (n : Nat) where
  treasury : Fin n
  principal : Asset
  reward : Asset
  tick : Nat
  positive : 0 < tick
  rate : Nat

abbrev Rows (n : Nat) := List (Fin n × Position)
abbrev Funds (n : Nat) := Fin n → Nat

def book (xs : Rows n) : Book := xs.map Prod.snd

def put (funds : Funds n) (owner : Fin n) (q : Nat) : Funds n :=
  fun x => funds x + if x = owner then q else 0

def heldBy (f : Position → Nat) (x : Fin n) (xs : Rows n) :=
  (xs.map fun row => if x = row.1 then f row.2 else 0).sum

def reward (v : Venue n) (p : Position) := Pricing.down p.accrued 1 v.tick

/-- Decompose successful calls at the sync, registration, checkpoint
    and payout boundaries. A rejected transaction contributes no steps.
    The model also permits stopping at an intermediate checkpoint. -/
inductive History (v : Venue n) (initial : State n) :
    State n → Farm → Rows n → Totals → Funds n → Prop
  | start (slot) : History v initial initial ⟨slot,0,⟨0,0,0⟩⟩ [] ⟨0,0,0,0,0,0⟩ (fun _ => 0)
  | register {s f xs a u} (x : Fin n) (away : x ≠ v.treasury)
      (past : History v initial s f xs a u) :
      History v initial s f ((x,fresh f.index) :: xs) a u
  | advance {s f xs a u} (slot) (forward : f.slot ≤ slot)
      (past : History v initial s f xs a u) :
      History v initial s (sync f slot v.rate a.stake 0) xs a u
  | fund {s t f xs a u} (slot) (forward : f.slot ≤ slot) (x : Fin n)
      (away : x ≠ v.treasury) (q) (positive : 0 < q) (aligned : v.tick ∣ q)
      (past : History v initial s f xs a u) (auth : Admit n)
      (ok : step auth s ⟨v.reward,.transfer x v.treasury q⟩ = some t) :
      History v initial t (sync f slot v.rate a.stake q) xs
        {a with funded := a.funded + q} (put u x q)
  | stake {s t f a u} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (q : Nat) (positive : 0 < q)
      (past : History v initial s f (l ++ (x,p) :: r) a u) (auth : Admit n)
      (ok : step auth s ⟨v.principal,.transfer x v.treasury q⟩ = some t) :
      History v initial t {f with index := (accrue f.index a.stake p).1}
        (l ++ (x,updated f.index a.stake p (p.stake+q)) :: r)
        (move a p.stake (p.stake+q)) u
  | unstake {s t f a u} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (q : Nat) (positive : 0 < q) (enough : q ≤ p.stake)
      (past : History v initial s f (l ++ (x,p) :: r) a u) (auth : Admit n)
      (ok : step auth s ⟨v.principal,.transfer v.treasury x q⟩ = some t) :
      History v initial t {f with index := (accrue f.index a.stake p).1}
        (l ++ (x,updated f.index a.stake p (p.stake-q)) :: r)
        (move a p.stake (p.stake-q)) u
  | accrueOnly {s f a u} (l r : Rows n) (x : Fin n) (p : Position)
      (past : History v initial s f (l ++ (x,p) :: r) a u) :
      History v initial s {f with index := (accrue f.index a.stake p).1}
        (l ++ (x,updated f.index a.stake p p.stake) :: r) a u
  | pay {s t f a u} (l r : Rows n) (x : Fin n) (away : x ≠ v.treasury)
      (p : Position) (positive : 0 < reward v p)
      (past : History v initial s f (l ++ (x,p) :: r) a u) (auth : Admit n)
      (ok : step auth s ⟨v.reward,.transfer v.treasury x (reward v p)⟩ = some t) :
      History v initial t f (l ++ (x,claim p v.tick) :: r)
        {a with distributed := a.distributed + reward v p} u

variable {v : Venue n} {initial s t : State n} {f : Farm} {xs : Rows n} {a : Totals}
  {u : Funds n} {auth : Admit n} {coin : Asset} {x y : Fin n} {q : Nat}

theorem projection (h : History v initial s f xs a u) :
    FarmLedger.History v.tick f (book xs) a := by
  induction h with
  | start slot => exact .start slot
  | register _ _ _ ih => exact .register ih
  | advance slot forward _ ih =>
    exact .advanceSlot ih slot _ 0 forward (Nat.dvd_zero _)
  | fund slot forward x away q positive aligned _ _ _ ih =>
    exact .advanceSlot ih slot _ q forward aligned
  | stake l r x _ p q _ _ _ _ ih =>
    simp only [book,List.map_append,List.map_cons] at ih ⊢
    exact .checkpoint _ _ p (p.stake+q) ih
  | unstake l r x _ p q _ _ _ _ _ ih =>
    simp only [book,List.map_append,List.map_cons] at ih ⊢
    exact .checkpoint _ _ p (p.stake-q) ih
  | accrueOnly l r x p _ ih =>
    simp only [book,List.map_append,List.map_cons] at ih ⊢
    have k := FarmLedger.History.checkpoint _ _ p p.stake ih
    simpa [move] using k
  | pay l r x _ p _ _ _ _ ih =>
    simp only [book,List.map_append,List.map_cons] at ih ⊢
    exact .pay _ _ p _ v.positive (Nat.dvd_refl _) ih

private theorem change (h : step auth s ⟨coin,.transfer x y q⟩ = some t)
    (asset : Asset) (who : Fin n) :
    t.balance asset who + (if asset = coin ∧ who = x then q else 0) =
      s.balance asset who + (if asset = coin ∧ who = y then q else 0) := by
  by_cases eq : asset = coin
  · subst asset
    simpa [Ledger.debit,Ledger.credit] using ((Ledger.exact_step h).2.1 who).2
  · simp [eq,(Ledger.frame h asset eq).2.2]

/-- In each asset the treasury has its opening balance, receipts and
    payouts in exact balance. Both sides can include the same asset. -/
theorem treasury (h : History v initial s f xs a u) (asset : Asset) :
    s.balance asset v.treasury + (if asset = v.principal then a.returned else 0) +
      (if asset = v.reward then a.distributed else 0) =
    initial.balance asset v.treasury + (if asset = v.principal then a.deposited else 0) +
      (if asset = v.reward then a.funded else 0) := by
  induction h with
  | start => simp
  | register _ _ _ ih | advance _ _ _ ih | accrueOnly _ _ _ _ _ ih => exact ih
  | fund _ _ _ away _ _ _ _ _ ok ih | pay _ _ _ away _ _ _ _ ok ih =>
    have delta := change ok asset v.treasury
    by_cases eq : asset = v.reward <;> simp [eq,Ne.symm away] at delta ih ⊢ <;> omega
  | stake _ _ _ away _ _ _ _ _ ok ih | unstake _ _ _ away _ _ _ _ _ _ ok ih =>
    have delta := change ok asset v.treasury
    by_cases eq : asset = v.principal <;> simp [eq,Ne.symm away,move] at delta ih ⊢ <;> omega


/-- Reconcile every non-treasury wallet, including multiple positions,
    rewards in the staking coin and funding by a staker. -/
theorem wallet (h : History v initial s f xs a u) (asset : Asset)
    (who : Fin n) (outside : who ≠ v.treasury) :
    s.balance asset who +
      (if asset = v.principal then heldBy Position.stake who xs else 0) +
      (if asset = v.reward then u who else 0) =
    initial.balance asset who +
      (if asset = v.reward then heldBy Position.claimed who xs else 0) := by
  induction h with
  | start => simp [heldBy]
  | register _ _ _ ih => simpa [heldBy,fresh] using ih
  | advance _ _ _ ih => exact ih
  | fund _ _ x away _ _ _ _ _ ok ih =>
    have delta := change ok asset who
    by_cases eq : asset = v.reward <;> by_cases own : who = x <;>
      simp [eq,own,outside,away,put] at delta ih ⊢ <;> omega
  | stake _ _ x away _ _ _ _ _ ok ih | unstake _ _ x away _ _ _ _ _ _ ok ih =>
    have delta := change ok asset who
    by_cases eq : asset = v.principal <;> by_cases own : who = x <;>
      simp [eq,own,outside,away,heldBy,updated,reset,accrue] at delta ih ⊢ <;> omega
  | accrueOnly _ _ _ _ _ ih => simpa [heldBy,updated,reset,accrue] using ih
  | pay _ _ x away _ _ _ _ ok ih =>
    have delta := change ok asset who
    by_cases eq : asset = v.reward <;> by_cases own : who = x <;>
      simp [eq,own,outside,away,heldBy,claim,reward] at delta ih ⊢ <;> omega

private theorem unchanged (h : step auth s ⟨coin,.transfer x y q⟩ = some t) (asset : Asset) :
    t.policy asset = s.policy asset ∧ t.supply asset = s.supply asset := by
  by_cases eq : asset = coin
  · subst asset
    exact ⟨Ledger.transfer_policy h, by
      simpa [Ledger.destroyed,Ledger.issued] using (Ledger.exact_step h).2.2⟩
  · exact ⟨(Ledger.frame h asset eq).1,(Ledger.frame h asset eq).2.1⟩

theorem supply (h : History v initial s f xs a u) (asset : Asset) :
    s.policy asset = initial.policy asset ∧ s.supply asset = initial.supply asset ∧
    (Ledger.Backed initial → Ledger.Backed s) := by
  induction h with
  | start => exact ⟨rfl,rfl,id⟩
  | register _ _ _ ih | advance _ _ _ ih | accrueOnly _ _ _ _ _ ih => exact ih
  | fund _ _ _ _ _ _ _ _ _ ok ih | pay _ _ _ _ _ _ _ _ ok ih
  | stake _ _ _ _ _ _ _ _ _ ok ih | unstake _ _ _ _ _ _ _ _ _ _ ok ih =>
    obtain ⟨policy,mass⟩ := unchanged ok asset
    exact ⟨policy.trans ih.1,mass.trans ih.2.1,fun h => Ledger.preserves ok (ih.2.2 h)⟩

/-- With distinct assets the exact stake balance is independent of the
    reward rounding allowance. No limit on the length of this history. -/
theorem principal (h : History v initial s f xs a u) (apart : v.principal ≠ v.reward) :
    s.balance v.principal v.treasury =
      initial.balance v.principal v.treasury + total (book xs) := by
  obtain ⟨stake,flow,_,_⟩ := FarmLedger.valid (projection h)
  have eq := treasury h v.principal
  simp [apart] at eq
  omega

/-- Even when the tokens coincide, the treasury covers stake and its
    opening balance while cumulative rounding is below one reward tick. -/
theorem protectedStake (h : History v initial s f xs a u)
    (bound : a.resizes < v.tick * scale) :
    initial.balance v.principal v.treasury + total (book xs) ≤
      s.balance v.principal v.treasury := by
  by_cases same : v.principal = v.reward
  · have eq := treasury h v.principal
    simp [same] at eq ⊢
    have valid := FarmLedger.valid (projection h)
    have cash := FarmLedger.cash_covered (projection h) bound
    have level := valid.stake
    omega
  · exact Nat.le_of_eq (principal h same).symm

/-- Cover unpaid amounts and unallocated budget as well when the sum
    of resize allowances is below one scale-28 unit. -/
theorem rewardReserve (h : History v initial s f xs a u) (bound : a.resizes < scale) :
    initial.balance v.reward v.treasury + f.budget + FarmLedger.unpaid f.index (book xs) +
      (if v.reward = v.principal then total (book xs) else 0) ≤ s.balance v.reward v.treasury := by
  obtain ⟨stake,flow,_,limit⟩ := FarmLedger.covered (projection h) bound
  have eq := treasury h v.reward
  by_cases same : v.reward = v.principal <;> simp [same] at eq ⊢ <;> omega

end SoraSwap.FarmCustody
