/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmGross
import SoraSwap.DlmmSeries

/-! Accumulate actual gross movements on every contiguous range. A
router forwarding payment occurs once on each side of the equation.
The signed cap and floor constrain the remaining movements. -/
namespace SoraSwap.DlmmExposure
open DlmmReturn (Notice)
open LiquidityPosted (Manager State)
open DlmmSeries (Chain principal)
open DlmmGross (routed forwarded)
open FundingLedger (change)
open FundingPlan (paid received)
open PostedHistory (Policy Batch)
open MultiSigner (Call)

variable {n : Nat} {c : Manager n} {d : Policy n} {w : Fin n} {x : Call n}
    {s z : State n} {rs : List (Notice n)} {r : Notice n} {bs : List (Batch n)}

def transit (c : Manager n) (w : Fin n) (side : Bool) (r : Notice n) :=
  if w = c.pool.router ∧ routed r = true then
    forwarded c.pool.market.asset r (c.pool.market.asset side) else 0

def limit (w : Fin n) (side : Bool) (r : Notice n) :=
  if w = r.actor then r.terms.cap side else 0

def least (w : Fin n) (side : Bool) (r : Notice n) :=
  if w = r.actor then r.terms.floor side else 0

def Limits (c : Manager n) (w : Fin n) (side : Bool)
    (bs : List (Batch n)) (rs : List (Notice n)) :=
  let f := change (.balance (c.pool.market.asset side) w)
  let offset := (rs.map (transit c w side)).sum
  let debits := paid f (principal bs)
  let credits := received f (principal bs)
  offset ≤ debits ∧ debits ≤ offset + (rs.map (limit w side)).sum ∧
    offset + (rs.map (least w side)).sum ≤ credits

theorem payment (ok : DlmmPayment.Paid d c s z x r) (away : w ≠ c.pool.market.vault)
    (side : Bool) :
    let f := change (.balance (c.pool.market.asset side) w)
    let offset := transit c w side r
    offset ≤ paid f x.inv.ops ∧ paid f x.inv.ops ≤ offset + limit w side r ∧
      offset + least w side r ≤ received f x.inv.ops := by
  let a := c.pool.market.asset side
  dsimp only [transit,limit,least]
  split
  · rename_i h
    obtain ⟨rfl,via⟩ := h
    obtain ⟨sent,got⟩ := DlmmGross.router ok via a
    by_cases same : c.pool.router = r.actor
    · have gross := DlmmGross.gross ok (.inr (.inl same)) a
      have floor := (DlmmGross.actor ok side).2
      rw [← same] at floor
      rw [ite_eq_left same,ite_eq_left same]
      unfold a at *
      omega
    · rw [ite_eq_right same,ite_eq_right same,sent,got]
      simp [a]
  · rename_i h
    have plain : w ≠ c.pool.router ∨ w = r.actor ∨ w = c.pool.market.vault ∨ routed r = false := by
      by_cases eq : w = c.pool.router
      · exact .inr (.inr (.inr (Bool.eq_false_iff.mpr fun via => h ⟨eq,via⟩)))
      · exact .inl eq
    obtain ⟨sent,got⟩ := DlmmGross.gross ok plain a
    rw [sent,got]
    by_cases same : w = r.actor
    · subst w
      simpa only [ite_true,Nat.zero_le,true_and,Nat.zero_add] using DlmmCash.bounds ok.cash side
    · simp [same,ok.cash.bystander w same away]

theorem gross (ok : Chain c s bs rs z) (away : w ≠ c.pool.market.vault) (side : Bool) :
    Limits c w side bs rs := by
  induction ok with
  | nil => simp [Limits,paid,received,principal]
  | cons one _ _ ih =>
    have next := payment one away side
    simp only [Limits,principal,List.flatMap_cons,PostedHistory.batch,paid,received,List.map_append,
      List.sum_append,List.map_cons,List.sum_cons] at next ih ⊢
    omega

theorem other (ok : Chain c s bs rs z) (a : Ledger.Asset)
    (base : a ≠ c.pool.market.asset true) (quote : a ≠ c.pool.market.asset false) :
    paid (change (.balance a w)) (principal bs) = 0 ∧
    received (change (.balance a w)) (principal bs) = 0 := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | cons one _ _ ih =>
    have next := DlmmGross.unrelated (w := w) one a base quote
    simp only [principal,List.flatMap_cons,PostedHistory.batch,paid,received,List.map_append,
      List.sum_append] at ih next ⊢
    omega

structure Certified (c : Manager n) (s z : State n) (bs : List (Batch n))
    (rs : List (Notice n)) : Prop where
  actual : Chain c s bs rs z
  funding : FundingReport.Report s.ledger z.ledger (principal bs)
  limits : ∀ w, w ≠ c.pool.market.vault → ∀ side, Limits c w side bs rs
  closing : Ledger.Backed z.ledger
  supply : z.ledger.supply = c.pool.market.initial.supply
  vault : ∀ side, let venue := c.pool.market
    let a := venue.asset side
    let bins := SwapHistory.book venue.keys z.now.inventory side
    z.ledger.balance a venue.vault = venue.initial.balance a venue.vault + BinLedger.assets bins ∧
    venue.initial.balance a venue.vault * BinFees.scale + BinLedger.obligations bins ≤
      z.ledger.balance a venue.vault * BinFees.scale

theorem certified (ok : Chain c s bs rs z) : Certified c s z bs rs := by
  obtain ⟨_,after,_,journal⟩ := DlmmSeries.endpoints ok
  have custody := LiquidityPosted.At.accounting (s := z) (c := c) ⟨after,rfl⟩
  exact ⟨ok,FundingReport.report journal,fun _ away => gross ok away,
    custody.1,funext custody.2.1.1,fun side => ⟨(custody.2.2 side).1,(custody.2.2 side).2.1⟩⟩

theorem range (ok : Chain c s bs rs z) (i k : Nat) :
    ∃ u v, Certified c s u (bs.take i) (rs.take i) ∧
      Certified c u v ((bs.drop i).take k) ((rs.drop i).take k) ∧
      Certified c v z (bs.drop (i+k)) (rs.drop (i+k)) := by
  obtain ⟨u,v,l,m,r⟩ := DlmmSeries.segment ok i k
  exact ⟨u,v,certified l,certified m,certified r⟩

end SoraSwap.DlmmExposure
