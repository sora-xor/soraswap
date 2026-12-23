/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationOrder

/-! Simultaneous replay at any cut, including ignored native events
between two principal operations. -/
namespace SoraSwap.NativeOperationReplay
open NativePhysicalTrace (relevant)
open NativeScale (Layout Matches)
open AssetHistory (Journal)
open Iroha (LedgerEvent replay)

variable {n : Nat} {s t u : Ledger.State n} {m : Layout n}
  {l v f : Iroha.Ledger} {es pre post : List LedgerEvent} {e : LedgerEvent}
  {rows : Journal n}

/-- Visible specifications and quantities omit account presence
    and the difference between missing and explicit zero balances. -/
structure Same (l v : Iroha.Ledger) : Prop where
  spec : l.spec = v.spec
  supply : l.supply = v.supply
  amount : ∀ k, l.amount k = v.amount k

theorem Same.matches (one : Same l v) (start : Matches m s l) : Matches m s v := by
  refine ⟨fun a => ?_,fun a => ?_,fun a i => ?_⟩
  · rw [← one.spec,start.spec]
  · rw [← one.supply,start.supply]
  · rw [← one.amount,start.balances]

theorem ignored (quiet : relevant e = false) (ok : e.apply l = .ok v) : Same l v := by
  have keep : ∀ k : Iroha.AssetKey, e.retires k.definition = false := by
    intro k
    cases e <;> first | rfl | contradiction
  have amounts (k) : l.amount k = v.amount k := by
    have eq := (Native.exact_event k ok (keep k)).2
    cases e <;> simp [relevant] at quiet <;> simpa [Native.credit,Native.debit,quiet] using eq.symm
  cases e with
  | account => cases ok; exact ⟨rfl,rfl,amounts⟩
  | move =>
    obtain ⟨_,_,_,_,_,supply,spec,_⟩ := Iroha.Ledger.move_ok ok
    exact ⟨spec.symm,supply.symm,amounts⟩
  | mint =>
    obtain ⟨_,_,spec,_,supply,_⟩ := Iroha.Ledger.mint_ok ok
    simp [relevant] at quiet
    exact ⟨spec.symm,funext fun d => by simp [supply,quiet],amounts⟩
  | burn =>
    obtain ⟨_,_,_,_,spec,_,supply,_⟩ := Iroha.Ledger.burn_ok ok
    simp [relevant] at quiet
    exact ⟨spec.symm,funext fun d => by simp [supply,quiet],amounts⟩
  | define | retire | relocate => contradiction

theorem aligned (initial : Matches m s l)
    (order : es.filter relevant = NativeScale.events m rows)
    (paid : AssetReplay.replay s rows = some t)
    (host : replay es l = .ok v) : Matches m t v := by
  induction es generalizing s l rows with
  | nil =>
    cases rows with
    | nil => cases host; cases paid; exact initial
    | cons => contradiction
  | cons x xs ih =>
    obtain ⟨b,step,tail⟩ := Iroha.replay_cons_ok host
    cases live : relevant x with
    | false =>
      rw [List.filter_cons,live] at order
      exact ih ((ignored live step).matches initial) order paid tail
    | true =>
      cases rows with
      | nil => simp [live,NativeScale.events] at order
      | cons head rest =>
        obtain ⟨entry,op⟩ := head
        simp only [List.filter_cons,live,ite_true,NativeScale.events,List.map_cons,
          List.cons.injEq] at order
        rw [AssetReplay.cons] at paid
        obtain ⟨a,applied,more⟩ := Option.bind_eq_some_iff.mp paid
        rw [order.1] at step
        exact ih (NativeScale.agree initial applied step).1 order.2 more tail

structure Boundary (m : Layout n) (s : Ledger.State n) (l : Iroha.Ledger) (rows : Journal n)
    (pre post : List LedgerEvent) (t : Ledger.State n) (f : Iroha.Ledger)
    (u : Ledger.State n) (v : Iroha.Ledger) : Prop where
  prior : replay pre l = .ok v
  remaining : replay post v = .ok f
  count : (pre.filter relevant).length ≤ rows.length
  order : pre.filter relevant = NativeScale.events m (rows.take (pre.filter relevant).length)
  before : AssetReplay.replay s (rows.take (pre.filter relevant).length) = some u
  after : AssetReplay.replay u (rows.drop (pre.filter relevant).length) = some t
  matched : Matches m u v
  backing : Ledger.Backed s → Ledger.Backed u

theorem cut (initial : Matches m s l)
    (order : es.filter relevant = NativeScale.events m rows)
    (paid : AssetReplay.replay s rows = some t)
    (host : replay es l = .ok f) (split : es = pre ++ post) :
    ∃ u v, Boundary m s l rows pre post t f u v := by
  rw [split,List.filter_append] at order
  have count : (pre.filter relevant).length ≤ rows.length := by
    have length := congrArg List.length order
    simp only [List.length_append,NativeScale.events,List.length_map] at length
    omega
  have early := congrArg (List.take (pre.filter relevant).length) order
  rw [List.take_left,NativeScale.events,← List.map_take,← List.map_take] at early
  rw [split,Iroha.replay_append] at host
  cases front : replay pre l with
  | error => simp [front] at host
  | ok v =>
    have back : replay post v = .ok f := by simpa only [front] using host
    rw [← List.take_append_drop (pre.filter relevant).length rows,AssetReplay.append] at paid
    obtain ⟨u,left,right⟩ := Option.bind_eq_some_iff.mp paid
    exact ⟨u,v,front,back,count,early,left,right,aligned initial early left front,
      (AssetReplay.reconciles left).1⟩

theorem Boundary.unique {a : Ledger.State n} {b : Iroha.Ledger}
    (one : Boundary m s l rows pre post t f u v)
    (two : Boundary m s l rows pre post t f a b) : u = a ∧ v = b :=
  ⟨Option.some.inj (one.before.symm.trans two.before),Except.ok.inj (one.prior.symm.trans two.prior)⟩

end SoraSwap.NativeOperationReplay
