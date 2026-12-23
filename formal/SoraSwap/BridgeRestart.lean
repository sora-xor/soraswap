/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRetirementBatch

/-! Common boundary between native payment review and subsequent signed
operations. Install an independently reconstructed balance view. Keep
the cash book's locks, both replay registers and the outbound history. -/
namespace SoraSwap.BridgeRestart
open BridgeRetirement (Book Trace)
open Settlement (Registry)
variable {n : Nat} {c : Registry n} {rows : List Nat} {s t : Book n}

def keys (c : Registry n) (rows : List Nat) (coin : Ledger.Asset) (vault : Fin n) :=
  rows.filter fun k => decide (c.homeDomain k = 0 ∧ c.asset k = coin ∧ c.vault k = vault)

def Ready (c : Registry n) (rows : List Nat) (s : Book n) :=
  Ledger.Backed s.cash.ledger ∧ rows.Nodup ∧
    (∀ k, 0 < s.cash.locked k → k ∈ rows ∧ c.homeDomain k = 0) ∧
    ∀ coin vault, ((keys c rows coin vault).map s.cash.locked).sum ≤ s.cash.ledger.balance coin vault

def install (s : Book n) (view : Ledger.State n) :=
  {s with cash := {s.cash with ledger := view}}

theorem retained (s : Book n) (view : Ledger.State n) :
    (install s view).cash.ledger = view ∧ (install s view).cash.locked = s.cash.locked ∧
    (install s view).cash.consumed = s.cash.consumed ∧ (install s view).burns = s.burns ∧
    (install s view).cash.outbound = s.cash.outbound ∧ (install s view).cash.nextNonce = s.cash.nextNonce :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {xor : Ledger.Asset} {view : Ledger.State n}
  {ps : List (BridgeRetirement.Permit n)} {xs : List (BridgeRetirement.Item n)}

theorem smaller (h : Trace c xor s ps xs t) (ks : List Nat) :
    (ks.map t.cash.locked).sum ≤ (ks.map s.cash.locked).sum := by
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have eq := h.cash.2.2.2 k
    simp only [List.map_cons,List.sum_cons]
    omega

theorem resume (h : Trace c xor s ps xs t) (initial : Ready c rows s)
    (balances : Ledger.Backed view) (others : ∀ a, a ≠ xor → view.balance a = s.cash.ledger.balance a)
    (coin : ∀ i, ((keys c rows xor i).map t.cash.locked).sum ≤ view.balance xor i) :
    Ready c rows (install t view) := by
  refine ⟨balances,initial.2.1,?_,?_⟩
  · intro k pos
    change 0 < t.cash.locked k at pos
    have eq := h.cash.2.2.2 k
    exact initial.2.2.1 k (by omega)
  · intro a i
    change ((keys c rows a i).map t.cash.locked).sum ≤ view.balance a i
    by_cases same : a = xor
    · subst a; exact coin i
    rw [others a same]
    exact Nat.le_trans (smaller h _) (initial.2.2.2 a i)

theorem noReuse {other : Registry n} {coin : Ledger.Asset} {u : Book n}
    {qs : List (BridgeRetirement.Permit n)} {ys : List (BridgeRetirement.Item n)}
    (first : Trace c xor s ps xs t) (second : Trace other coin (install t view) qs ys u) :
    (∀ i ∈ BridgeRetirement.burned ps, i ∉ BridgeRetirement.burned qs) ∧
    (∀ i ∈ BridgeRetirement.messages ps, i ∉ BridgeRetirement.messages qs) := by
  constructor
  · intro i before after
    apply second.burns.2.2 i after
    change i ∈ t.burns
    rw [first.burns.1]
    exact List.mem_append_left _ (List.mem_reverse.mpr before)
  · intro i before after
    exact Bool.false_ne_true ((second.consumed.2.2 i after).symm.trans
      ((first.consumed.1 i).mpr (.inl before)))

end SoraSwap.BridgeRestart
