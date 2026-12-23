/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationReplay

/-! Compare two successful Iroha replays using only the retained events.
Account flags and storage of zero balances require the full trace. -/
namespace SoraSwap.NativeOperationView
open NativePhysicalTrace (relevant)
open NativeOperationReplay (Same ignored)
open Iroha (LedgerEvent replay)

variable {l u v w : Iroha.Ledger} {e : LedgerEvent} {es xs : List LedgerEvent}

theorem trans (one : Same l u) (two : Same u v) : Same l v :=
  ⟨one.spec.trans two.spec,one.supply.trans two.supply,
    fun k => (one.amount k).trans (two.amount k)⟩

theorem symm (one : Same l u) : Same u l :=
  ⟨one.spec.symm,one.supply.symm,fun k => (one.amount k).symm⟩

theorem advance (start : Same l u) (left : e.apply l = .ok v) (right : e.apply u = .ok w) :
    Same v w := by
  have spec : v.spec = w.spec := by
    funext d
    rw [NativeExact.next_spec left,NativeExact.next_spec right,start.spec]
  suffices h : v.supply = w.supply ∧ ∀ k, v.amount k = w.amount k from ⟨spec,h.1,h.2⟩
  cases e with
  | move =>
    obtain ⟨_,_,_,_,_,s1,_,_,a1⟩ := Iroha.Ledger.move_ok left
    obtain ⟨_,_,_,_,_,s2,_,_,a2⟩ := Iroha.Ledger.move_ok right
    exact ⟨by rw [s1,s2,start.supply],fun k => by simp only [a1,a2,start.amount]⟩
  | mint =>
    obtain ⟨_,_,_,_,s1,a1⟩ := Iroha.Ledger.mint_ok left
    obtain ⟨_,_,_,_,s2,a2⟩ := Iroha.Ledger.mint_ok right
    exact ⟨funext fun d => by rw [s1,s2,start.supply],fun k => by simp only [a1,a2,start.amount]⟩
  | burn =>
    obtain ⟨_,_,_,_,_,_,s1,a1⟩ := Iroha.Ledger.burn_ok left
    obtain ⟨_,_,_,_,_,_,s2,a2⟩ := Iroha.Ledger.burn_ok right
    exact ⟨funext fun d => by rw [s1,s2,start.supply],fun k => by simp only [a1,a2,start.amount]⟩
  | relocate =>
    obtain ⟨_,_,_,s1,_,_,a1⟩ := Iroha.Ledger.relocate_ok left
    obtain ⟨_,_,_,s2,_,_,a2⟩ := Iroha.Ledger.relocate_ok right
    exact ⟨by rw [s1,s2,start.supply],fun k => by simp only [a1,a2,start.amount]⟩
  | account =>
    cases left
    cases right
    exact ⟨start.supply,start.amount⟩
  | define | retire =>
    simp only [LedgerEvent.apply] at left right
    split at left
    · contradiction
    split at right
    · contradiction
    cases left
    cases right
    first
    | exact ⟨start.supply,start.amount⟩
    | refine ⟨by simp [start.supply],fun k => ?_⟩
      have amounts := start.amount k
      simp only [Iroha.Ledger.amount] at amounts ⊢
      split <;> first | rfl | exact amounts

theorem quiet (empty : es.filter relevant = []) (ok : replay es l = .ok v) : Same l v := by
  induction es generalizing l with
  | nil => cases ok; exact ⟨rfl,rfl,fun _ => rfl⟩
  | cons x rest ih =>
    obtain ⟨_,first,tail⟩ := Iroha.replay_cons_ok ok
    cases yes : relevant x with
    | true => simp [yes] at empty
    | false =>
      rw [List.filter_cons,yes] at empty
      exact trans (ignored yes first) (ih empty tail)

/-- Success of each replay is essential. Presence can affect admission. -/
theorem compare (start : Same l u) (order : es.filter relevant = xs.filter relevant)
    (left : replay es l = .ok v) (right : replay xs u = .ok w) : Same v w := by
  induction es generalizing xs l u with
  | nil =>
    cases left
    exact trans start (quiet order.symm right)
  | cons x rest ih =>
    obtain ⟨mid,first,tail⟩ := Iroha.replay_cons_ok left
    cases live : relevant x with
    | false =>
      rw [List.filter_cons,live] at order
      exact ih (trans (symm (ignored live first)) start) order tail right
    | true =>
      rw [List.filter_cons,live,ite_eq_left rfl] at order
      induction xs generalizing u with
      | nil => contradiction
      | cons y more inner =>
        obtain ⟨other,step,last⟩ := Iroha.replay_cons_ok right
        cases hit : relevant y with
        | false =>
          rw [List.filter_cons,hit] at order
          exact inner (trans start (ignored hit step)) order last
        | true =>
          rw [List.filter_cons,hit,ite_eq_left rfl] at order
          obtain ⟨rfl,same⟩ := List.cons.inj order
          exact ih (advance start first step) same tail last

/-- What remains to identify the full ledger once quantities agree. -/
structure Extra (l u v : Iroha.Ledger) (es xs : List LedgerEvent) : Prop where
  accounts : ∀ a, es.foldl (NativeStored.existence a) (l.account a) =
    xs.foldl (NativeStored.existence a) (u.account a)
  zeros : ∀ k, v.amount k = 0 → es.foldl (NativeStored.flag k) (l.bal k).isSome =
    xs.foldl (NativeStored.flag k) (u.bal k).isSome

theorem exact (start : Same l u) (order : es.filter relevant = xs.filter relevant)
    (left : replay es l = .ok v) (right : replay xs u = .ok w) :
    v = w ↔ Extra l u v es xs := by
  constructor
  · rintro rfl
    constructor
    · intro a
      rw [← NativeStored.account left,← NativeStored.account right]
    · intro k zero
      exact (NativeStored.zero left k (fun _ => rfl) zero).symm.trans
        (NativeStored.zero right k (fun _ => rfl) zero)
  · intro extra
    have same := compare start order left right
    have ac : v.account = w.account := by
      funext a
      rw [NativeStored.account left,NativeStored.account right,extra.accounts]
    have bal : v.bal = w.bal := by
      funext k
      rw [NativeStored.balance left,NativeStored.balance right,← same.amount]
      by_cases zero : v.amount k = 0
      · rw [extra.zeros _ zero]
      · simp [NativeStored.cell,zero]
    obtain ⟨spec,supply,_⟩ := same
    cases v
    cases w
    rw [Iroha.Ledger.mk.injEq]
    exact ⟨spec,bal,supply,ac⟩

end SoraSwap.NativeOperationView
