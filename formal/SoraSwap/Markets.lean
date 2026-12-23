import SoraSwap.Pricing
import SoraSwap.Accounting

/-!
RWA request terms and portfolio margin from rwa/market.ko and
margin/portfolio_margin.ko. Assume successful host calls, valid record lookup,
representable arithmetic, authenticated actors and stable market configuration.
A reported share count is a controller's input. Market outstanding shares and
the ledger's supply are separate quantities. No off-chain valuation is proved.
-/
namespace SoraSwap.Markets
open Ledger

namespace Redemption

variable {n : Nat}

structure Terms (n : Nat) where
  owner : Fin n
  controller : Fin n
  custody : Fin n
  share : Asset
  nav : Asset
  amount : Nat
  price : Nat
  scale : Nat
  tick : Nat
  deadline : Nat

def payout (r : Terms n) := Pricing.down (r.amount * r.price) r.scale r.tick

theorem fixed_price (r : Terms n) (hd : 0 < r.scale) (ht : 0 < r.tick) :
    payout r * r.scale ≤ r.amount * r.price ∧
    r.amount * r.price < (payout r + r.tick) * r.scale ∧ r.tick ∣ payout r :=
  Pricing.floor_spec _ _ _ hd ht

structure Book where
  reserved : Nat
  outstanding : Nat

/-- Accounting for one market across unrelated requests and NAV reports. -/
inductive Change : Book → Book → Prop
  | report (s : Book) (total : Nat) (enough : s.reserved ≤ total) :
    Change s ⟨s.reserved, total⟩
  | reserve (s : Book) (q : Nat) (room : q ≤ s.outstanding - s.reserved) :
    Change s ⟨s.reserved + q, s.outstanding⟩
  | settle (s : Book) (q : Nat) (held : q ≤ s.reserved) :
    Change s ⟨s.reserved - q, s.outstanding - q⟩
  | cancel (s : Book) (q : Nat) (held : q ≤ s.reserved) :
    Change s ⟨s.reserved - q, s.outstanding⟩

theorem backed {s t : Book} (old : s.reserved ≤ s.outstanding) (h : Change s t) :
    t.reserved ≤ t.outstanding := by
  cases h <;> dsimp <;> omega

inductive Phase (n : Nat) where
  | fresh
  | pending (r : Terms n)
  | settled | cancelled

/-- One redemption ID. A NAV report or change of the settlement window
    does not write this record. Cancellation remains possible after expiry. -/
inductive Call : Phase n → Fin n → Nat → List (Op n) → Phase n → Prop
  | request (r : Terms n) (slot : Nat) (positive : 0 < r.amount ∧ 0 < payout r) :
    Call .fresh r.owner slot [⟨r.share, .transfer r.owner r.custody r.amount⟩] (.pending r)
  | settle (r : Terms n) (slot : Nat) (timely : slot ≤ r.deadline) :
    Call (.pending r) r.controller slot
      [⟨r.nav, .transfer r.controller r.owner (payout r)⟩,
       ⟨r.share, .transfer r.custody r.controller r.amount⟩] .settled
  | cancel (r : Terms n) (slot : Nat) :
    Call (.pending r) r.owner slot [⟨r.share, .transfer r.custody r.owner r.amount⟩] .cancelled

theorem terminal {r : Terms n} {actor : Fin n} {slot : Nat} {ops : List (Op n)}
    {t : Phase n} (h : Call (.pending r) actor slot ops t) :
    ((t = .settled ∧ actor = r.controller ∧ slot ≤ r.deadline) ∨
      (t = .cancelled ∧ actor = r.owner)) ∧
    ∀ a k xs u, ¬ Call t a k xs u := by
  cases h
  · next timely => exact ⟨.inl ⟨rfl, rfl, timely⟩, fun _ _ _ _ again => nomatch again⟩
  · exact ⟨.inr ⟨rfl, rfl⟩, fun _ _ _ _ again => nomatch again⟩

/-- Net effects of the request plus its resolution, with no intervening
    ledger activity. Aliasing is allowed, including controller = owner. -/
theorem round_trip {r : Terms n} {a b : Fin n} {i j : Nat} {xs ys : List (Op n)}
    {auth : Admit n} {s t : State n} {final : Phase n}
    (opened : Call .fresh a i xs (.pending r)) (resolved : Call (.pending r) b j ys final)
    (ok : run auth s (xs ++ ys) = some t) (coin : Asset) (acct : Fin n) :
    t.supply coin = s.supply coin ∧
      (final = .cancelled → t.balance coin acct = s.balance coin acct) ∧
      (final = .settled →
        t.balance coin acct +
          (if r.share = coin then if acct = r.owner then r.amount else 0 else 0) +
          (if r.nav = coin then if acct = r.controller then payout r else 0 else 0) =
        s.balance coin acct +
          (if r.share = coin then if acct = r.controller then r.amount else 0 else 0) +
          (if r.nav = coin then if acct = r.owner then payout r else 0 else 0)) := by
  have d := Accounting.exact_batch coin acct ok
  cases opened
  cases resolved <;> simp [Accounting.sumFor, debit, credit, destroyed, issued] at d ⊢ <;> omega

end Redemption

namespace Margin

/-- Risk weight and threshold are encoded at scale S = 10^28. The shifted
    branch in recalc multiplies both sides of the ratio by the same factor. -/
def S : Nat := 10 ^ 28

def health (collateral exposure weight : Nat) :=
  if exposure = 0 then 10000 * S
  else collateral * 100000000 * S * S / (exposure * weight)

theorem shift_exact (num den factor : Nat) (positive : 0 < factor) :
    (num * factor) / (den * factor) = num / den := Nat.mul_div_mul_right _ _ positive

theorem withdrawal (collateral exposure weight threshold amount : Nat)
    (positive : 0 < exposure) (weightOK : 0 < weight)
    (funded : amount ≤ collateral) :
    (threshold ≤ health (collateral - amount) exposure weight ↔
      threshold * (exposure * weight) + amount * 100000000 * S * S ≤
        collateral * 100000000 * S * S) := by
  rw [health, ite_eq_right (Nat.ne_of_gt positive),
    Nat.le_div_iff_mul_le (Nat.mul_pos positive weightOK)]
  have add : (collateral - amount) * 100000000 * S * S + amount * 100000000 * S * S =
      collateral * 100000000 * S * S := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel funded]
  omega

def seize (collateral exposure penalty tick : Nat) :=
  min collateral (Pricing.down (exposure * (10000 * S + penalty)) (10000 * S) tick)

theorem liquidation (collateral exposure penalty tick : Nat)
    (exactInput : tick ∣ collateral) (ht : 0 < tick) :
    let q := seize collateral exposure penalty tick
    q ≤ collateral ∧ (collateral - q) + q = collateral ∧ tick ∣ q ∧
      tick ∣ (collateral - q) ∧ q * (10000 * S) ≤ exposure * (10000 * S + penalty) := by
  have cap := Nat.min_le_left collateral
    (Pricing.down (exposure * (10000 * S + penalty)) (10000 * S) tick)
  have h := Pricing.floor_spec (exposure * (10000 * S + penalty)) (10000 * S) tick
    (by decide) ht
  have dv : tick ∣ seize collateral exposure penalty tick := by
    unfold seize
    cases Nat.le_total collateral (Pricing.down (exposure * (10000 * S + penalty)) (10000 * S) tick)
    · next le => rwa [Nat.min_eq_left le]
    · next le => rw [Nat.min_eq_right le]; exact h.2.2
  exact ⟨cap, Nat.sub_add_cancel cap, dv, Nat.dvd_sub exactInput dv,
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_right _ _)) h.1⟩

end Margin
end SoraSwap.Markets
