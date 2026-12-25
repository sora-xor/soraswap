/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBridgeLink
import NativeBridgeCredits

/-!
Compare the native balance with the sum of all local reservations
mapped to that balance. A local retirement changes a liability and
issues no payment. Only the native movement changes the balance.
-/
namespace SoraSwap.NativeBridgeReserve
open Iroha Iroha.Isi.Governance Iroha.Isi.Governance.Sccp
open NativeBridgeBatch (Mandate Observation Evidence)
open BridgeRetirement (Book Item Permit Retired)
open BridgeClaims (units)
open NativeScale (Layout)
set_option Elab.async false
open NativeBridgeLink (Registry vault link catalog)
open NativeBridgeCredits (credit)

variable {P : Type} {n : Nat} {b : Registry n} {e : Env P}
  {v : World (State P)} {s t : Book n} {m : Mandate n} {o : Observation P n}
  {xs : List Nat} {a : AssetKey}

def sumLocks (b : Registry n) (s : Book n) (a : AssetKey) (ks : List Nat) :=
  (ks.map fun k => if a = vault b k then s.cash.locked k else 0).sum

def held (b : Registry n) (s : Book n) (a : AssetKey) := sumLocks b s a b.keys

def Backed (b : Registry n) (s : Book n) (l : Iroha.Ledger) :=
  ∀ a, held b s a ≤ l.amount a

def slack (b : Registry n) (s : Book n) (l : Iroha.Ledger) (a : AssetKey) :=
  l.amount a - held b s a

theorem change (note : Retired b.localRoutes b.xor s t m.permit o.item)
    (keys : xs.Nodup) (a : AssetKey) :
    sumLocks b t a xs + (if m.permit.key ∈ xs ∧ a = vault b m.permit.key
      then units m.permit.payout else 0) = sumLocks b s a xs := by
  induction xs with
  | nil => simp [sumLocks]
  | cons k ks ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp keys
    have rest := ih distinct
    have one := note.debit k
    have head (u : Book n) : sumLocks b u a (k :: ks) =
        (if a = vault b k then u.cash.locked k else 0) + sumLocks b u a ks := rfl
    rw [head,head]
    by_cases hit : k = m.permit.key
    · subst k
      by_cases same : a = vault b m.permit.key <;> simp [same,fresh] at one rest ⊢ <;> omega
    · simp only [if_neg hit] at one
      simp only [List.mem_cons,Ne.symm hit,false_or]
      split <;> omega

structure Receipt (b : Registry n) (e : Env P) (v : World (State P))
    (s t : Book n) (m : Mandate n) (o : Observation P n) : Prop where
  catalogued : catalog b e.asset = true
  assigned : link b e.asset m = true
  localCall : Retired b.localRoutes b.xor s t m.permit o.item
  native : Evidence e b.localRoutes b.xor v m o
  exactPlans : NativeBridgeCredits.check e m o = true

theorem Receipt.binding (h : Receipt b e v s t m o) :
    NativeBridgeLink.Bound b e m o :=
  NativeBridgeLink.bound h.assigned h.native

theorem Receipt.wallet (h : Receipt b e v s t m o) (a : AssetKey) :
    o.later.ledger.amount a + NativeBridgeCredits.debit e m a =
      o.prior.ledger.amount a + credit e m a :=
  NativeBridgeCredits.wallet h.native h.exactPlans a

theorem Receipt.reserves (h : Receipt b e v s t m o) (a : AssetKey) :
    held b t a + NativeBridgeCredits.debit e m a = held b s a := by
  have nd := (NativeBridgeLink.catalog_iff.mp h.catalogued).2.1
  have bound := NativeBridgeLink.link_iff.mp h.assigned
  simpa only [held,bound.1,true_and,bound.2.2.2.2,NativeBridgeCredits.debit,NativeBridgeCredits.key]
    using change (b := b) (m := m) (o := o) h.localCall nd a

theorem Receipt.margin (h : Receipt b e v s t m o) (a : AssetKey) :
    o.later.ledger.amount a + held b s a =
      o.prior.ledger.amount a + held b t a + credit e m a := by
  have debit := h.reserves a
  have pay := h.wallet a
  omega

theorem Receipt.protected (h : Receipt b e v s t m o) (safe : Backed b s o.prior.ledger) :
    Backed b t o.later.ledger ∧ ∀ a, slack b t o.later.ledger a =
      slack b s o.prior.ledger a + credit e m a := by
  constructor <;> intro a <;> have := h.margin a <;> specialize safe a
  · omega
  · unfold slack; omega

/-- Sum only the keys in the supplied inventory. A wallet outside that
    inventory cannot have a positive tracked obligation. -/
theorem absent (outside : ∀ k ∈ xs, a ≠ vault b k) (s : Book n) :
    sumLocks b s a xs = 0 := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    have neq := outside k List.mem_cons_self
    change (if a = vault b k then s.cash.locked k else 0) + sumLocks b s a ks = 0
    rw [if_neg neq,ih (fun j mem => outside j (List.mem_cons_of_mem _ mem))]

end SoraSwap.NativeBridgeReserve

open Lean in
run_elab do
  for name in #[
      `SoraSwap.NativeBridgeReserve.change,
      `SoraSwap.NativeBridgeReserve.Receipt.binding,
      `SoraSwap.NativeBridgeReserve.Receipt.wallet,
      `SoraSwap.NativeBridgeReserve.Receipt.reserves,
      `SoraSwap.NativeBridgeReserve.Receipt.margin,
      `SoraSwap.NativeBridgeReserve.Receipt.protected,
      `SoraSwap.NativeBridgeReserve.absent] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

