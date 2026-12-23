/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xPublic

/-!
Witnesses for the generated public postconditions alone. These quantities
are not asserted to arise from a quote. Asset 0 serves as N3X, USDT and
USDC simultaneously. Asset 1 serves as KUSD. Account 0 is the owner and
depositor, 1 the vault, and 2 an independent fee recipient.
-/
namespace SoraSwap.N3xPublicExamples
open N3xPublic
open Ledger (Asset)

def balances (user vault recipient : Int × Int) (coin : Asset) (who : Fin 3) : Int :=
  let row := if who = 0 then user else if who = 1 then vault else recipient
  if coin = 0 then row.1 else if coin = 1 then row.2 else 0

def opening : View 3 where
  vault := 1
  owner := 0
  usdt := 0
  usdc := 0
  kusd := 1
  token := 0
  basket := ⟨0,0,15⟩
  fees := ⟨0,0,0⟩
  total := 15
  mintFees := 0
  redeemFees := 0
  supply := fun coin => if coin = 0 then 15 else if coin = 1 then 30 else 0
  balance := balances (15,15) (0,15) (0,0)

def legs : Amounts := ⟨2,3,5⟩

/-- The depositor spends five units of asset 0 in either case. -/
def minted (observed : Bool) : View 3 :=
  { opening with
    basket := ⟨2,3,20⟩
    total := 25
    supply := fun coin => if coin = 0 then 25 else if coin = 1 then 30 else 0
    balance := balances (if observed then 20 else 10,10) (5,20) (0,0) }

theorem deposited (observed : Bool) : Deposit opening (minted observed) 0 legs 10 where
  config := by decide +revert
  accounting := by decide +revert
  inputs := by decide
  growing := by decide +revert
  issued := rfl
  total := rfl
  distinct := by decide +revert
  positive := by decide
  first := rfl
  second := rfl
  third := rfl
  usdt := by decide +revert
  usdc := by decide +revert
  kusd := by decide +revert
  userToken := by decide +revert
  vaultToken := rfl
  otherToken := by decide +revert
  outside := by
    intro who coin outside
    simp [minted,opening] at outside
    simp [minted,opening,balances,outside]
  supplies := by
    intro coin
    by_cases token : coin = 0 <;> simp [minted,opening,token]

/-- Each alternative also permits the corresponding reverse burn. -/
theorem redeemed (observed : Bool) : Redeem (minted observed) opening 0 10 10 where
  config := by decide +revert
  accounting := by decide +revert
  growing := by decide +revert
  nonincrease := by decide +revert
  destroyed := rfl
  total := rfl
  distinct := by decide
  positive := by decide
  paid := by decide
  released := rfl
  balances := by
    rw [forall_comm]
    intro coin
    by_cases a : coin = 0
    · subst coin; cases observed <;> decide
    by_cases b : coin = 1
    · subst coin; cases observed <;> decide
    simp [minted,opening,balances,a,b]
  supplies := by
    intro coin
    by_cases token : coin = 0 <;> simp [minted,opening,token]

theorem observed_round_trip :
    Settlement opening (minted true) 0 10 ∧ Settlement (minted true) opening 0 (-10) ∧
    visible opening (minted true) 0 = 10 ∧ visible (minted true) opening 0 = -10 ∧
    (minted true).unseen 0 = opening.unseen 0 ∧ opening.unseen 0 = 0 :=
  ⟨deposit (deposited true),redeem (redeemed true),rfl,rfl,rfl,rfl⟩

theorem separate_round_trip :
    Settlement opening (minted false) 0 10 ∧ Settlement (minted false) opening 0 (-10) ∧
    visible opening (minted false) 0 = 0 ∧ visible (minted false) opening 0 = 0 ∧
    (minted false).unseen 0 = 10 ∧ opening.unseen 0 = 0 := by
  have first := deposit (deposited false)
  have last := redeem (redeemed false)
  exact ⟨first,last,(first.separate (by decide)).1,(last.separate (by decide)).1,rfl,rfl⟩

/-- Move one token unit from the depositor to account 2. Both assets
    still sum to their supplies, but the unrelated row must not change. -/
def diverted : View 3 :=
  { minted true with balance := balances (19,10) (5,20) (1,0) }

theorem rejects_diversion :
    diverted.unseen 0 = 0 ∧ diverted.unseen 1 = 0 ∧ ¬ Deposit opening diverted 0 legs 10 := by
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have fixed := (deposit ok).other 0 (who := 2) (by decide) (by decide)
  exact (by decide : diverted.balance 0 2 ≠ opening.balance 0 2) fixed

/-- A separate fee book with the same overlapping asset definitions. -/
def accrued : View 3 :=
  { opening with mintFees := 6, redeemFees := 4, fees := legs, balance := balances (10,10) (5,20) (0,0) }

def paid : View 3 :=
  { opening with mintFees := 6, redeemFees := 4, balance := balances (10,10) (0,15) (5,5) }

theorem claimed_fees : Fees accrued paid 0 2 10 where
  config := by decide
  accounting := by decide
  nonnegative := by decide
  retained := by decide
  supplies := fun _ => rfl
  owner := rfl
  distinct := by decide
  positive := by decide
  released := rfl
  cleared := by decide
  balances := by
    rw [forall_comm]
    intro coin
    by_cases a : coin = 0
    · subst coin; decide
    by_cases b : coin = 1
    · subst coin; decide
    simp [paid,accrued,opening,balances,a,b]

theorem fee_recipient :
    Settlement accrued paid 2 0 ∧ payout accrued paid = legs ∧
    paid.balance 0 2 = 5 ∧ paid.balance 1 2 = 5 ∧
    ∀ next owner recipient amount, ¬ Fees paid next owner recipient amount :=
  ⟨fees claimed_fees,(claimed claimed_fees).2.1,rfl,rfl,fun _ _ _ _ => claimed_fees.once⟩


/-- Even when the payment and the minted token have the same identifier,
    a second transfer to the vault cannot satisfy the deposit clauses. -/
theorem rejects_double_charge {n : Nat} {s t u : View n} {user : Fin n} {x : Amounts}
    {q r : Int} (original : Deposit s t user x q) (same : s.usdt = s.token)
    (positive : 0 < x.usdt)
    (repeatCredit : u.balance s.usdt s.vault = t.balance s.token s.vault + x.usdt) :
    ¬ Deposit s u user x r := by
  intro retry
  have one := (deposit original).balance s.token s.vault
  have two := (deposit retry).balance s.token s.vault
  rw [deposit_qty original] at one
  rw [deposit_qty retry] at two
  rw [same] at repeatCredit
  simp only [Ne.symm (deposit original).distinct,↓reduceIte] at one two
  omega

def charged : View 3 :=
  { minted true with
    fees := legs
    mintFees := 16
    redeemFees := 4
    balance := balances (10,0) (10,25) (5,5) }

def finalBook : View 3 :=
  { charged with fees := ⟨0,0,0⟩, balance := balances (10,0) (5,20) (10,10) }

theorem charged_deposit : Deposit paid charged 0 ⟨4,6,10⟩ 10 where
  config := by decide
  accounting := by decide
  inputs := by decide
  growing := by decide
  issued := rfl
  total := rfl
  distinct := by decide
  positive := by decide
  first := rfl
  second := rfl
  third := rfl
  usdt := by decide
  usdc := by decide
  kusd := by decide
  userToken := by decide
  vaultToken := rfl
  otherToken := by decide
  outside := by
    intro who coin outside
    simp [charged,minted,opening] at outside
    simp [charged,paid,minted,opening,balances,outside]
  supplies := by
    intro coin
    by_cases token : coin = 0 <;> simp [charged,paid,minted,opening,token]

theorem claimed_again : Fees charged finalBook 0 2 10 where
  config := by decide
  accounting := by decide
  nonnegative := by decide
  retained := by decide
  supplies := fun _ => rfl
  owner := rfl
  distinct := by decide
  positive := by decide
  released := rfl
  cleared := by decide
  balances := by
    rw [forall_comm]
    intro coin
    by_cases a : coin = 0
    · subst coin; decide
    by_cases b : coin = 1
    · subst coin; decide
    simp [finalBook,charged,minted,opening,balances,a,b]

def withdrawals : List (Action 3) :=
  [.claim 0 2 10, .mint 0 ⟨4,6,10⟩ 10, .claim 0 2 10]

theorem two_claims :
    History accrued withdrawals finalBook ∧
    (withdrawals.map Action.paid).sum = 20 ∧
    finalBook.balance 0 2 = 10 ∧ finalBook.balance 1 2 = 10 ∧
    finalBook.reserved = 0 ∧ finalBook.accrued - accrued.accrued = 10 :=
  ⟨.cons (t := paid) claimed_fees (.cons (t := charged) charged_deposit
    (.cons (t := finalBook) claimed_again .nil)),rfl,rfl,rfl,rfl,rfl⟩

end SoraSwap.N3xPublicExamples
