/- SPDX-License-Identifier: Apache-2.0 -/
import NativePortfolioProof
import SoraSwap.FundingHistory

/-!
Recompute the least opening funds from the physical receipt, including
supply destroyed by burns. Zero and account metadata events need no
balance. The chronological witness still counts their positions.
-/
namespace SoraSwap.NativeFundingPeak
open NativeSeries (Settings Block steps)
open NativeSeriesProof (Origin)
open NativeScale (Layout Matches)
open NativePortfolioProof (events)
open NativePhysicalTrace (relevant)
open NativeWallet (paid received)
open NativeProgram (Store)
open NativeCompact (Record)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open FundingLedger (Cell change amount required)
open FundingPlan (Flow total)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record} {maximum : Nat}
  {m : Layout n} {c : Cell n} {e : LedgerEvent}

def quantity (m : Layout n) (l : Iroha.Ledger) : Cell n → Nat
  | .balance a i => l.amount (m.key a i)
  | .supply a => l.supply (m.id a)

def flow (m : Layout n) : Cell n → LedgerEvent → Flow
  | .balance a i, e => ⟨paid (m.key a i) e,received (m.key a i) e⟩
  | .supply a, .burn k q => if m.id a = k.definition then ⟨q,0⟩ else FundingPlan.empty
  | .supply a, .mint k q => if m.id a = k.definition then ⟨0,q⟩ else FundingPlan.empty
  | .supply _, _ => FundingPlan.empty

def summary (m : Layout n) (os : List Record) (c : Cell n) := total (flow m c) (events os)

theorem correspondence {l : Iroha.Ledger} (matchLedger : Matches m s l) (c : Cell n) :
    quantity m l c = amount s c := by
  cases c with
  | balance a i => exact matchLedger.balances a i
  | supply a => exact matchLedger.supply a

theorem principal (m : Layout n) (c : Cell n) (o : Ledger.Op n) :
    flow m c (m.event o) = change c o := by
  cases o with
  | mk b act =>
    cases c with
    | balance a i =>
      cases act <;> by_cases h : a = b <;>
        simp [Layout.event,flow,change,paid,received,Ledger.debit,Ledger.credit,h,FundingPlan.empty]
    | supply a =>
      cases act <;> by_cases h : a = b <;>
        simp [Layout.event,flow,change,Ledger.issued,Ledger.destroyed,Layout.definition,h,FundingPlan.empty]

theorem ignored (quiet : relevant e = false) : flow m c e = FundingPlan.empty := by
  cases e <;> simp [relevant] at quiet
  all_goals cases c <;> simp [flow,paid,received,quiet,FundingPlan.empty]

theorem filtered (m : Layout n) (c : Cell n) (es : List LedgerEvent) :
    total (flow m c) es = total (flow m c) (es.filter relevant) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases flag : relevant e with
    | true => simp [flag,total,ih]
    | false => simp [flag,total,ih,ignored flag,FundingPlan.join,FundingPlan.empty]

theorem mapped (m : Layout n) (c : Cell n) (xs : List (Ledger.Op n)) :
    total (flow m c) (xs.map m.event) = total (change c) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,total,total,principal,ih]

def operations (s : Ledger.State n) (bs : List (Block p n)) :=
  FundingHistory.ops s (MultiSigner.invocations (steps bs))

theorem exact (r : NativeSeriesProof.Report entries table fs d s w bs z os maximum) (c : Cell n) :
    summary d.layout os c = total (change c) (operations s bs) := by
  unfold summary events
  rw [filtered,r.assembled.shape]
  change total _ ((NativeSeriesProof.physical bs).filter relevant) = _
  rw [r.assembled.order]
  exact mapped _ c _

def Witness (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (os : List Record) (c : Cell n) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent) :=
  FundingPeak.Peak (flow d.layout c) (events os) pre e post ∧ relevant e = true ∧
    Origin entries table fs d s w bs z pre e post

theorem witness (r : NativeSeriesProof.Report entries table fs d s w bs z os maximum)
    (positive : 0 < (summary d.layout os c).need) :
    ∃ pre e post, Witness entries table fs d s w bs z os c pre e post := by
  obtain ⟨pre,e,post,peak⟩ := FundingPeak.peak positive
  have live : relevant e = true := by
    cases h : relevant e with
    | true => rfl
    | false =>
      have pos := peak.positive
      rw [ignored h] at pos
      exact (Nat.not_lt_zero _ pos).elim
  exact ⟨pre,e,post,peak,live,r.every _ _ _ peak.miss.cut live⟩

theorem unique {l l' r r' : List LedgerEvent} {e' : LedgerEvent}
    (one : Witness entries table fs d s w bs z os c l e r)
    (two : Witness entries table fs d s w bs z os c l' e' r') :
    l = l' ∧ e = e' ∧ r = r' :=
  FundingPeak.unique one.1.miss two.1.miss

end SoraSwap.NativeFundingPeak
