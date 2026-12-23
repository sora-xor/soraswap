import SoraSwap.Ledger
import SoraSwap.Twamm
import SoraSwap.Reserves

/-!
Positive principal transfers in remove_stale_twamm and sync_series.
None means there is no positive transfer on this path, including zero
refunds, missing rows and rejected calls. Some is a candidate, not a
sufficient condition for acceptance. Assume the selected order or series
and configured accounts, asset IDs and partitions reflect storage, the
caller and role are authenticated, arithmetic is representable, and slot
operations and the other checks in the enclosing transaction succeed.
Use the Twamm assumptions for order history. Ledger.step describes just
the admitted principal leg, excluding separate fees and maintenance.
-/
namespace SoraSwap.AssetRefunds

variable {n : Nat}

structure Payment (n : Nat) where
  src : Fin n
  dst : Fin n
  asset : Ledger.Asset
  amount : Nat

structure Round (n : Nat) where
  writer : Option (Fin n)
  openNotional : Nat
  pool : Reserves.Pool

namespace Projection

def stale (registered : Bool) (vault owner : Fin n) (base quoteAsset direction limit : Nat)
    (s : Twamm.State) : Option (Payment n) :=
  if registered ∧ s.skips > limit ∧ s.status = .live ∧ (direction = 1 ∨ direction = 0) ∧
      s.remaining > 0 ∧ vault ≠ owner then
    some ⟨vault, owner, if direction = 1 then base else quoteAsset, s.remaining⟩
  else none

def closed (s : Twamm.State) : Twamm.State :=
  { s with remaining := 0, status := .stale, refunded := s.refunded + s.remaining }

def sync (admin known : Bool) (caller factoryOwner vault : Fin n) (asset : Nat)
    (s : Round n) : Option (Payment n) :=
  if admin ∧ factoryOwner = caller ∧ known ∧ s.openNotional = 0 ∧ s.pool.selected > 0 ∧
      s.pool.earmarked ≥ s.pool.selected ∧ s.writer ≠ some vault then
    s.writer.map fun w => ⟨vault, w, asset, s.pool.selected⟩
  else none

def refunded (s : Round n) : Round n :=
  { s with writer := none, pool := { s.pool with
      cash := s.pool.cash - s.pool.selected
      selected := s.pool.selected - s.pool.selected
      earmarked := s.pool.earmarked - s.pool.selected } }

end Projection

open Projection

def Paid (auth : Ledger.Admit n) (l m : Ledger.State n) (p : Payment n) :=
  Ledger.step auth l ⟨p.asset, .transfer p.src p.dst p.amount⟩ = some m

/-- In either refund, the keeper or administrator cannot receive the
    payment unless they are also the recorded recipient. -/
theorem exact_payment {auth : Ledger.Admit n} {l m : Ledger.State n} {p : Payment n}
    (separate : p.src ≠ p.dst) (paid : Paid auth l m p) :
    m.balance p.asset p.src + p.amount = l.balance p.asset p.src ∧
    m.balance p.asset p.dst = l.balance p.asset p.dst + p.amount ∧
    (∀ a i, a ≠ p.asset ∨ (i ≠ p.src ∧ i ≠ p.dst) → m.balance a i = l.balance a i) ∧
    m.supply = l.supply := by
  obtain ⟨_,balance,supply⟩ := Ledger.exact_step paid
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Ledger.debit, Ledger.credit, separate] using (balance p.src).2
  · simpa [Ledger.debit, Ledger.credit, Ne.symm separate] using (balance p.dst).2
  · intro a i h
    by_cases same : a = p.asset
    · subst a
      obtain ⟨src,dst⟩ := h.resolve_left (by simp)
      simpa [Ledger.debit, Ledger.credit, src, dst] using (balance i).2
    · rw [(Ledger.frame paid a same).2.2]
  · funext a
    by_cases same : a = p.asset
    · subst a
      simpa [Ledger.destroyed, Ledger.issued] using supply
    · exact (Ledger.frame paid a same).2.1

/-- No caller restriction. After stale closure the order can still claim
    output, but even a later skip-limit change cannot pay its input again. -/
theorem stale_refund {registered : Bool} {vault owner : Fin n} {base quoteAsset direction limit : Nat}
    {o : Twamm.Order} {s : Twamm.State} {p : Payment n}
    (bound : owner.val = o.owner) (sound : Twamm.Sound o s)
    (limits : 0 < limit ∧ limit ≤ 1000000)
    (plan : stale registered vault owner base quoteAsset direction limit s = some p) :
    registered ∧ s.status = .live ∧ limit < s.skips ∧ p.src = vault ∧ p.dst = owner ∧
    p.src ≠ p.dst ∧ p.asset = (if direction = 1 then base else quoteAsset) ∧
    p.amount = s.remaining ∧ s.executedIn + p.amount = o.total ∧
    (∀ caller, Twamm.Step o s (.refund caller p.dst.val p.amount true) (closed s)) ∧
    ∀ t, Twamm.Run o (closed s) t → ∀ nextLimit,
      stale registered vault owner base quoteAsset direction nextLimit t = none := by
  unfold stale at plan
  split at plan
  · rename_i ok
    obtain ⟨present,skips,live,_,_,distinct⟩ := ok
    cases plan
    have transition (caller : Nat) :
        Twamm.Step o s (.refund caller owner.val s.remaining true) (closed s) := by
      rw [bound]
      exact .close caller limit true live limits skips
    obtain ⟨_,_,_,_,principal,_,_,inactive⟩ := Twamm.refund_exact sound (transition 0)
    refine ⟨present, live, skips, rfl, rfl, distinct, rfl, rfl, principal, transition, ?_⟩
    intro t later nextLimit
    have hs := (Twamm.closed_forever inactive later).1
    simp [stale, hs, inactive]
  · contradiction

/-- Replacing an existing round transfers precisely its free balance.
    Locked funds, other writers' balances and surplus remain intact. -/
theorem writer_refund {admin known : Bool} {caller factoryOwner vault : Fin n} {asset : Nat}
    {s : Round n} {p : Payment n} {auth : Ledger.Admit n} {l m : Ledger.State n}
    (backed : Reserves.Backed s.pool) (cash : s.pool.cash = l.balance asset vault)
    (plan : sync admin known caller factoryOwner vault asset s = some p) (paid : Paid auth l m p) :
    admin ∧ factoryOwner = caller ∧ known ∧ s.openNotional = 0 ∧
    p.src = vault ∧ p.src ≠ p.dst ∧ s.writer = some p.dst ∧ p.asset = asset ∧
    p.amount = s.pool.selected ∧ (refunded s).writer = none ∧ (refunded s).pool.selected = 0 ∧
    (refunded s).pool.cash = m.balance asset vault ∧ (refunded s).pool.reserved = s.pool.reserved ∧
    (refunded s).pool.earmarked + p.amount = s.pool.earmarked ∧
    Reserves.Backed (refunded s).pool ∧ Reserves.surplus (refunded s).pool = Reserves.surplus s.pool ∧
    sync admin known caller factoryOwner vault asset (refunded s) = none := by
  unfold sync at plan
  split at plan
  · rename_i ok
    obtain ⟨role,owner,present,idle,_,enough,separate⟩ := ok
    obtain ⟨w,writer,rfl⟩ := Option.map_eq_some_iff.mp plan
    have distinct : vault ≠ w := by rintro rfl; exact separate writer
    have debit := (exact_payment distinct paid).1
    have reserve := (Reserves.Options.writer_funding backed s.pool.selected).2.2 (Nat.le_refl _)
    refine ⟨role,owner,present,idle,rfl,distinct,writer,rfl,rfl,rfl,Nat.sub_self _,?_,rfl,
      Nat.sub_add_cancel enough,reserve.1,reserve.2,?_⟩
    · change s.pool.cash - s.pool.selected = m.balance asset vault
      rw [cash]
      exact Nat.sub_eq_of_eq_add debit.symm
    · simp [sync, refunded]
  · contradiction

end SoraSwap.AssetRefunds
