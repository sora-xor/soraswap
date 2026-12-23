/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmLegHistory

/-! At a payment boundary, base and quote can be at different stages.
Select a whole authenticated book separately for each side, according
to the actual transfer touching that side of the vault. -/
namespace SoraSwap.DlmmLegBacking
open LiquidityPosted (Manager State Ready)
open DlmmSlots (indices accrued payout)
open DlmmCustody (view reserves pots)
open CodeC10DlmmSequence (Bundle Entry Opened)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmWitness (Frame)
open DlmmVerify (Observation)
open DlmmReturn (Notice)
open MultiSigner (Call)
open FundingLedger (book)
open DlmmLegs (coins)
open DlmmLegBalances (endpoint)

variable {n : Nat} {c : Manager n} {s t : State n} {side : Bool}
    {k : StateCell.Codec} {o : Observation n} {names : Names}
    {db : StatePoint.Store} {f : Frame} {b : Bundle} {x : Call n} {r : Notice n}

def switched (c : Manager n) (x : Call n) (i : Nat) (side : Bool) :=
  decide (c.pool.market.asset side ∈ coins c.pool.market.vault (x.inv.ops.take i))

def chosen (c : Manager n) (s t : State n) (x : Call n) (i : Nat) (side : Bool) :=
  endpoint s t c.pool.market.vault (c.pool.market.asset side) (x.inv.ops.take i)

structure Backing (c : Manager n) (s : State n) (side : Bool) (held issued : Nat) : Prop where
  supply : issued = c.pool.market.initial.supply (c.pool.market.asset side)
  shares : ∀ bin ∈ s.market.keys,
    ((DlmmSlots.slots s bin).map (DlmmSlots.shares s side)).sum = (view s bin).total
  positions : (indices s).Nodup
  coverage :
    let bins := s.market.keys.map (view s)
    let initial := c.pool.market.initial.balance (c.pool.market.asset side) c.pool.market.vault
    held = initial + reserves bins side + pots bins side ∧
    ((indices s).map (accrued s side)).sum ≤ pots bins side * BinFees.scale ∧
    initial * BinFees.scale + (reserves bins side * BinFees.scale +
      ((indices s).map (accrued s side)).sum) ≤ held * BinFees.scale ∧
    ∀ tick, 0 < tick →
      ((indices s).map (payout s side tick)).sum ≤ pots bins side ∧
      initial + reserves bins side + ((indices s).map (payout s side tick)).sum ≤ held

theorem backed (ready : Ready c s) (side : Bool) :
    Backing c s side (s.ledger.balance (c.pool.market.asset side) c.pool.market.vault)
      (s.ledger.supply (c.pool.market.asset side)) := by
  have full := DlmmCustody.custody ready ((DlmmCustody.aligned_iff ready).mpr rfl)
  refine ⟨congrFun full.supply _,fun _ mem => DlmmSlots.supply ready mem side,DlmmSlots.nodup _,?_⟩
  dsimp only
  rw [DlmmSlots.fees ready]
  exact ⟨(full.vault side).1,(full.funding side).1,(full.vault side).2,
    fun _ pos => ⟨(DlmmSlots.funded ready side pos).1,(DlmmSlots.funded ready side pos).2.1⟩⟩

def Evidence (names : Names) (c : Manager n) (s t : State n) (db : StatePoint.Store)
    (f : Frame) (b : Bundle) (k : StateCell.Codec) (o : Observation n) (x : Call n)
    (i : Nat) (side : Bool) (held issued : Nat) :=
  let moved := switched c x i side
  let state := chosen c s t x i side
  Opened k o c state names (if moved then f.1 else db)
    (if moved then b.after else b.prior) (if moved then b.later else b.earlier) ∧
  Backing c state side held issued

theorem atLeg (entry : Entry names c s t db f b k o x r) (i : Nat) (side : Bool) :
    let u := book s.ledger (x.inv.ops.take i)
    let a := c.pool.market.asset side
    Evidence names c s t db f b k o x i side (u.balance a c.pool.market.vault) (u.supply a) := by
  have paid := entry.paid
  have full := DlmmLegs.transfers paid
  have anyPrefix : DlmmLegs.Transfers (x.inv.ops.take i) :=
    fun op mem => full op (List.mem_of_mem_take mem)
  have supply : t.ledger.supply = s.ledger.supply := by
    rw [paid.funding.journal.closed]
    exact (DlmmLegBalances.unchanged full s.ledger).1
  dsimp only [Evidence,chosen,switched]
  rw [DlmmLegBalances.ordinary paid (.inr (.inr (.inl rfl))),
    (DlmmLegBalances.unchanged anyPrefix s.ledger).1]
  unfold endpoint
  by_cases seen : c.pool.market.asset side ∈ coins c.pool.market.vault (x.inv.ops.take i)
  · simp only [seen,decide_true,ite_true,← supply]
    exact ⟨entry.after,backed paid.after side⟩
  · simp only [seen,decide_false,Bool.false_eq_true,ite_false]
    exact ⟨entry.before,backed paid.prior side⟩

theorem permanent (c : Manager n) (x : Call n) (side : Bool) {i j : Nat}
    (earlier : i ≤ j) (yes : switched c x i side) : switched c x j side := by
  obtain ⟨op,member,hit⟩ := List.mem_filterMap.mp (of_decide_eq_true yes)
  have mem : op ∈ (x.inv.ops.take j).take i := by
    rw [List.take_take,Nat.min_eq_left earlier]
    exact member
  exact decide_eq_true (List.mem_filterMap.mpr ⟨op,List.mem_of_mem_take mem,hit⟩)

end SoraSwap.DlmmLegBacking
