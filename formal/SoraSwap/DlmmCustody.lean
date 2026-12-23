/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmPosition
import SoraSwap.DlmmPaymentExamples

/-! Vault balances from projected bin rows. Each tracked key contributes
once, including retired bins with outstanding fee credits. Position books,
ledger balances and the market configuration come from the reachable
model. Authentication of the projection is a separate obligation. -/
namespace SoraSwap.DlmmCustody
open LiquidityPosted (Manager State Ready)
open BinFees (scale owed supply payout Book)

structure Row where
  base : Nat
  quote : Nat
  basePot : Nat
  quotePot : Nat
  baseGrowth : Nat
  quoteGrowth : Nat
  total : Nat
  deriving DecidableEq, Repr

def Row.reserve (r : Row) (side : Bool) := if side then r.base else r.quote
def Row.pot (r : Row) (side : Bool) := if side then r.basePot else r.quotePot
def Row.growth (r : Row) (side : Bool) := if side then r.baseGrowth else r.quoteGrowth

/-- Pair rows with keys in order. Neither list can have an extra suffix. -/
inductive Forall₂ {α β : Type} (rel : α → β → Prop) : List α → List β → Prop
  | nil : Forall₂ rel [] []
  | cons {a b as bs} (head : rel a b) (tail : Forall₂ rel as bs) :
      Forall₂ rel (a :: as) (b :: bs)

variable {n : Nat} {c : Manager n} {s : State n} {k : Int} {r : Row}
  {keys : List Int} {rows : List Row}

structure Aligned (s : State n) (k : Int) (r : Row) : Prop where
  base : r.base = (s.now.inventory k true).reserve
  quote : r.quote = (s.now.inventory k false).reserve
  basePot : r.basePot = (s.now.inventory k true).pot
  quotePot : r.quotePot = (s.now.inventory k false).pot
  baseGrowth : r.baseGrowth = (s.now.inventory k true).growth
  quoteGrowth : r.quoteGrowth = (s.now.inventory k false).growth
  baseTotal : r.total = (s.now.inventory k true).total
  quoteTotal : r.total = (s.now.inventory k false).total

def view (s : State n) (k : Int) : Row :=
  let b := s.now.inventory k true
  let q := s.now.inventory k false
  ⟨b.reserve,q.reserve,b.pot,q.pot,b.growth,q.growth,b.total⟩

theorem aligned (ready : Ready c s) (hit : k ∈ s.market.keys) :
    Aligned s k (view s k) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,((LiquidityHistory.preserved ready.2).sound.paired k hit).total⟩

theorem determined (ok : Aligned s k r) : r = view s k := by
  cases r
  obtain ⟨a,b,d,e,f,g,h,_⟩ := ok
  simp only [view,Row.mk.injEq]
  exact ⟨a,b,d,e,f,g,h⟩

theorem canonical (ok : Forall₂ (Aligned s) keys rows) :
    rows = keys.map (view s) := by
  induction ok with
  | nil => rfl
  | cons hit _ ih => rw [List.map_cons,determined hit,ih]

theorem aligned_iff (ready : Ready c s) :
    Forall₂ (Aligned s) s.market.keys rows ↔ rows = s.market.keys.map (view s) := by
  refine ⟨canonical,?_⟩
  rintro rfl
  suffices ∀ ks : List Int, (∀ k ∈ ks, k ∈ s.market.keys) →
      Forall₂ (Aligned s) ks (ks.map (view s)) from this _ (fun _ h => h)
  intro ks
  induction ks with
  | nil => exact fun _ => .nil
  | cons k ks ih =>
    intro sub
    exact .cons (aligned ready (sub k (by simp))) (ih fun j h => sub j (List.mem_cons_of_mem k h))

def check (s : State n) (rows : List Row) :=
  decide (rows = s.market.keys.map (view s))

theorem checked (ready : Ready c s) :
    check s rows = true ↔ Forall₂ (Aligned s) s.market.keys rows := by
  rw [check,decide_eq_true_eq,aligned_iff ready]

/-- Fee claims at a common transfer tick on the current book. -/
def payments (growth tick : Nat) (ps : Book) :=
  (ps.map (payout growth tick)).sum

theorem payments_le (growth : Nat) {tick : Nat} (positive : 0 < tick) (ps : Book) :
    payments growth tick ps * scale ≤ owed growth ps := by
  induction ps with
  | nil => simp [payments,owed]
  | cons p ps ih =>
    have head := Nat.le_trans
      (Nat.mul_le_mul_right scale (BinFees.payable growth tick p positive).1)
      (BinFees.checkpoint growth p)
    simp only [payments,owed,List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add head ih

/-- Simultaneous coverage uses the whole fee obligation before rounding.
Zero share supply forces zero reserves but allows outstanding fee credits. -/
structure Funded (s : State n) (k : Int) (r : Row) : Prop where
  row : Aligned s k r
  tracked : k ∈ s.market.keys
  live : k ∈ s.market.live ↔ 0 < r.total
  indexed : (s.now.cache.cache k).isSome = true ↔ 0 < r.total
  retired : k ∉ s.market.live → r.total = 0 ∧ r.base = 0 ∧ r.quote = 0
  shares : ∀ side, r.total = supply (s.now.inventory k side).positions
  debt : ∀ side, ∀ p ∈ (s.now.inventory k side).positions, p.debt ≤ r.growth side
  covered : ∀ side, owed (r.growth side) (s.now.inventory k side).positions ≤ r.pot side * scale
  payable : ∀ side tick, 0 < tick →
    payments (r.growth side) tick (s.now.inventory k side).positions ≤ r.pot side

theorem funded (ready : Ready c s) (key : k ∈ s.market.keys) (ok : Aligned s k r) :
    Funded s k r := by
  have safe := (LiquidityHistory.preserved ready.2).sound
  have valid (d : Bool) : BinLedger.Valid (s.now.inventory k d) :=
    (BinLedger.custody (safe.accounts d)).1 _
      (List.mem_map_of_mem (f := fun j => s.now.inventory j d) key)
  have equal (d : Bool) : r.total = (s.now.inventory k d).total := by
    cases d
    · exact ok.quoteTotal
    · exact ok.baseTotal
  have covered (d : Bool) : BinFees.Reachable (r.growth d) (r.pot d)
      (s.now.inventory k d).positions := by
    rw [determined ok]
    cases d <;> exact (valid _).covered
  have live : k ∈ s.market.live ↔ 0 < r.total := by
    rw [ok.baseTotal]
    exact safe.indexed k key
  refine ⟨ok,key,live,?_,?_,fun d => (equal d).trans (valid d).issued,
    fun d => DlmmPosition.checkpoint (covered d),fun d => BinFees.solvent (covered d),?_⟩
  · rw [ok.baseTotal]
    exact LiquidityHistory.membership ready.2 key true
  · intro gone
    have zero := Nat.eq_zero_of_not_pos (mt live.mpr gone)
    refine ⟨zero,?_,?_⟩
    · rw [ok.base]
      exact (valid true).retired (ok.baseTotal.symm.trans zero)
    · rw [ok.quote]
      exact (valid false).retired (ok.quoteTotal.symm.trans zero)
  · intro d tick pos
    have bound := Nat.le_trans (payments_le _ pos _) (BinFees.solvent (covered d))
    exact Nat.le_of_mul_le_mul_right bound (by rw [BinFees.scale_value]; decide)

theorem fundRows (ready : Ready c s) (ok : Forall₂ (Aligned s) keys rows)
    (tracked : ∀ k ∈ keys, k ∈ s.market.keys) : Forall₂ (Funded s) keys rows := by
  induction ok with
  | nil => exact .nil
  | cons hit _ ih =>
    exact .cons (funded ready (tracked _ (by simp)) hit)
      (ih fun j h => tracked j (List.mem_cons_of_mem _ h))

theorem indexed {i : Nat} (ok : Forall₂ (Funded s) keys rows) (atKey : keys[i]? = some k) :
    ∃ r, rows[i]? = some r ∧ Funded s k r := by
  induction ok generalizing i with
  | nil => simp at atKey
  | cons hit _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj atKey
      exact ⟨_,rfl,hit⟩
    | succ j => exact ih atKey

def reserves (rows : List Row) (side : Bool) :=
  (rows.map fun r => r.reserve side).sum

def pots (rows : List Row) (side : Bool) :=
  (rows.map fun r => r.pot side).sum

/-- Fee obligations in scaled units. Each growth value comes from its
projected row, and shares, debt and accrued credits come from the model. -/
def fees (s : State n) (keys : List Int) (rows : List Row) (side : Bool) :=
  (keys.zipWith (fun k (r : Row) =>
    owed (r.growth side) (s.now.inventory k side).positions) rows).sum

def claims (s : State n) (keys : List Int) (rows : List Row) (side : Bool) (tick : Nat) :=
  (keys.zipWith (fun k (r : Row) =>
    payments (r.growth side) tick (s.now.inventory k side).positions) rows).sum

theorem totals (ok : Forall₂ (Funded s) keys rows) (side : Bool) :
    let bins := SwapHistory.book keys s.now.inventory side
    BinLedger.assets bins = reserves rows side + pots rows side ∧
    BinLedger.obligations bins = reserves rows side * scale + fees s keys rows side ∧
    fees s keys rows side ≤ pots rows side * scale ∧
    ∀ tick, 0 < tick → claims s keys rows side tick * scale ≤ fees s keys rows side := by
  induction ok with
  | nil =>
    simp [SwapHistory.book,BinLedger.assets,BinLedger.obligations,reserves,pots,fees,claims]
  | @cons k r ks rs head _ ih =>
    obtain ⟨balance,required,funds,allClaims⟩ := ih
    have exactRow : BinLedger.held (s.now.inventory k side) = r.reserve side + r.pot side ∧
        (s.now.inventory k side).reserve = r.reserve side ∧
        (s.now.inventory k side).growth = r.growth side := by
      rw [determined head.row]
      cases side <;> exact ⟨rfl,rfl,rfl⟩
    simp only [SwapHistory.book,BinLedger.assets,BinLedger.obligations,reserves,pots,fees,claims,
      List.map_cons,List.sum_cons,List.zipWith_cons_cons,Nat.add_mul,
      exactRow.1,exactRow.2.1,exactRow.2.2] at balance required funds allClaims ⊢
    refine ⟨by omega,by omega,Nat.add_le_add (head.covered side) funds,?_⟩
    intro tick pos
    exact Nat.add_le_add (payments_le _ pos _) (allClaims tick pos)

structure Backed (c : Manager n) (s : State n) (rows : List Row) : Prop where
  aligned : Forall₂ (Aligned s) s.market.keys rows
  size : rows.length = s.market.keys.length
  bins : Forall₂ (Funded s) s.market.keys rows
  each : ∀ (i : Nat) k, s.market.keys[i]? = some k → ∃ r, rows[i]? = some r ∧ Funded s k r
  ledger : Ledger.Backed s.ledger
  supply : s.ledger.supply = c.pool.market.initial.supply
  other : ∀ a, a ≠ c.pool.market.asset true → a ≠ c.pool.market.asset false →
    s.ledger.balance a = c.pool.market.initial.balance a
  vault : ∀ side, let venue := c.pool.market
    let asset := venue.asset side
    let initial := venue.initial.balance asset venue.vault
    let held := s.ledger.balance asset venue.vault
    held = initial + reserves rows side + pots rows side ∧
    initial * scale + (reserves rows side * scale + fees s s.market.keys rows side) ≤ held * scale
  funding : ∀ side, fees s s.market.keys rows side ≤ pots rows side * scale ∧
    ∀ tick, 0 < tick → claims s s.market.keys rows side tick ≤ pots rows side

theorem custody (ready : Ready c s) (matchRows : Forall₂ (Aligned s) s.market.keys rows) :
    Backed c s rows := by
  have allBins := fundRows ready matchRows (fun _ hit => hit)
  obtain ⟨backed,frame,accounts⟩ :=
    LiquidityPosted.At.accounting (s := s) (c := c) ⟨ready,rfl⟩
  refine ⟨matchRows,by rw [canonical matchRows,List.length_map],allBins,
    fun _ _ atKey => indexed allBins atKey,backed,funext frame.1,frame.2,?_,?_⟩
  · intro side
    obtain ⟨balance,obligations,_⟩ := accounts side
    have keys := (LiquidityHistory.preserved ready.2).keys
    obtain ⟨assets,required,_⟩ := totals allBins side
    rw [← keys,assets,← Nat.add_assoc] at balance
    rw [← keys,required] at obligations
    exact ⟨balance,obligations⟩
  · intro side
    obtain ⟨_,_,funds,enough⟩ := totals allBins side
    refine ⟨funds,fun tick pos => ?_⟩
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans (enough tick pos) funds)
      (by rw [BinFees.scale_value]; decide)

theorem accepted (ready : Ready c s) (ok : check s rows = true) : Backed c s rows :=
  custody ready ((checked ready).mp ok)

theorem unique {other : List Row} (one : Backed c s rows) (two : Backed c s other) :
    rows = other :=
  (canonical one.aligned).trans (canonical two.aligned).symm

open LiquidityPostedExamples (unit manager start traded paid)
open SwapIntentExamples (amount)

def empty : Row := ⟨0,0,0,0,0,0,0⟩
def mixed : Row := ⟨amount,4 * unit,0,0,0,0,6 * unit⟩

set_option maxRecDepth 4096 in
theorem lifecycle :
    Backed manager start [empty] ∧
    Backed manager traded [mixed] ∧
    Backed manager paid [empty] ∧
    traded.ledger.balance 10 1 = amount + mixed.base ∧
    traded.ledger.balance 11 1 = 4 * unit + mixed.quote ∧
    paid.ledger.balance 11 1 = 4 * unit := by
  have settled := DlmmPaymentExamples.settled
  exact ⟨accepted LiquidityPostedExamples.ready (by decide +kernel),
    accepted settled.2.1.after (by decide +kernel),accepted settled.2.2.after (by decide +kernel),
    rfl,rfl,rfl⟩

set_option maxRecDepth 4096 in
theorem rejected :
    check traded [] = false ∧ check traded [mixed,mixed] = false ∧
    check traded [{mixed with base := amount - 1,basePot := 1}] = false ∧
    check traded [{mixed with quoteGrowth := 1}] = false ∧
    check paid [mixed] = false := by
  decide +kernel

/-- A reachable single-asset fee book can retain the entire pot on
retirement. Eleven units accrue before withdrawal and one comes from
reserve dust. At a ten-unit tick two credit units stay unpaid. -/
theorem remaining :
    let growth := 55 * 10^27
    let ps : Book := [⟨0,growth,12⟩]
    BinFees.Reachable growth 12 ps ∧ supply ps = 0 ∧ owed growth ps = 12 * scale ∧
    payments growth 10 ps = 10 := by
  have first : BinFees.Reachable 0 0 [⟨0,0,0⟩] := .register .empty
  have minted := BinFees.Reachable.change (l := []) (r := []) 2 0 first
  simp only [BinFees.replace,BinFees.settle,BinFees.scale_value] at minted
  have live : BinFees.Reachable 0 0 [⟨2,0,0⟩] := minted
  have accrued := BinFees.Reachable.credit 11 (by decide) live
  have retired := BinFees.Reachable.change (l := []) (r := []) 0 1 accrued
  simp only [BinFees.replace,BinFees.settle,BinFees.scale_value] at retired
  refine ⟨retired,rfl,?_,?_⟩
  · simp only [owed,List.map_cons,BinFees.due,BinFees.scale_value]
    rfl
  · simp only [payments,List.map_cons,BinFees.payout,BinFees.settle,BinFees.scale_value]
    rfl

end SoraSwap.DlmmCustody
