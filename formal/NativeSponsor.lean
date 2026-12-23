/- SPDX-License-Identifier: Apache-2.0 -/
import NativeTransactionFees
import SoraSwap.SponsorPrivacy
import SoraSwap.SponsorHistory

/-! Replay the physical movements of sponsor-paid transactions.
Only the shared custody account is a fee source. A vault debit
and a custody debit are two views of the same charge. -/
namespace SoraSwap.NativeSponsor

open SigningFiles (Bytes)
open SponsorPayment (Host Store Paid)
open SponsorPolicy (Request)
open SponsorHistory (History Row byProgram counted destroyed)
open SponsorRejection (Context Report)
open NativeTransactionFees (events wallet Receipt)
open NativeScale (Matches Ready)
open FeeLimits (Bill charges)
open FeeLedger (Layout)
open ManifestFees (Canonical total)

variable {n : Nat} {m : NativeScale.Layout n} {h : Host n}
    {s u : Store n} {w v : Iroha.Ledger} {q : Request} {b : Bill}

theorem movement (ok : Paid h q s b u) (signed : Canonical q.intent.limits)
    (prior : Matches m s.ledger w) (live : Iroha.replay (events m h.layout none b) w = .ok v) :
    Receipt m h.layout h.custody none b q.intent.limits s.ledger u.ledger w v := by
  exact NativeTransactionFees.reconcile prior ok.movement live (SponsorPayment.owned ok)
    signed (SponsorFlows.permission ok.debits).1

theorem realize {auth : Ledger.Admit n} (ok : Paid h q s b u) (signed : Canonical q.intent.limits)
    (prior : Matches m s.ledger w) (safe : LedgerScale.Safe m.scale s.ledger)
    (checked : h.authorize = LedgerScale.checked m.scale auth)
    (ready : ∀ o ∈ FeeLedger.ops h.layout none b, Ready m w o) :
    ∃ v, Iroha.replay (events m h.layout none b) w = .ok v ∧
      Receipt m h.layout h.custody none b q.intent.limits s.ledger u.ledger w v := by
  have run := ok.movement
  rw [checked] at run
  exact NativeTransactionFees.positive prior safe (by simp) ready run
    (SponsorPayment.owned ok) signed (SponsorFlows.permission ok.debits).1

def custody (m : NativeScale.Layout n) (l : Layout n) (a : Bytes) (w : Iroha.Ledger) :=
  w.amount (m.key (l.index a) l.gasPayer)

theorem reconcile (ok : Paid h q s b u) (signed : Canonical q.intent.limits)
    (prior : Matches m s.ledger w) (live : Iroha.replay (events m h.layout none b) w = .ok v)
    (a : Bytes) :
    custody m h.layout a v + total a (charges b) =
      custody m h.layout a w + SponsorPool.extra h.layout b a ∧
    (u.book q.program a).vault + total a (charges b) = (s.book q.program a).vault ∧
    total a (charges b) ≤ total a q.intent.limits ∧
    (∀ i, h.layout.owner i ≠ h.custody →
      w.amount (m.key (h.layout.index a) i) ≤ v.amount (m.key (h.layout.index a) i)) := by
  have reconciled := movement ok signed prior live
  obtain ⟨eq,le,_⟩ := SponsorFlows.bounded ok.debits signed a
  refine ⟨?_,eq,le,?_⟩
  · unfold custody
    rw [reconciled.matchesEnd.balances,prior.balances]
    exact SponsorPool.physical ok a
  · intro i other
    rw [reconciled.other i other]
    exact Nat.le_add_right ..

def rejectedEvents (m : NativeScale.Layout n) (c : Context n) (y : Report n) :=
  match y.bill with
  | none => []
  | some b => events m c.input.layout none b

theorem rejected {c : Context n} {y : Report n} {e : RejectionBinding.External}
    (bound : SponsorAudit.Bound c y e) (prior : Matches m c.input.initial w)
    (live : Iroha.replay (rejectedEvents m c y) w = .ok v) (a : Bytes) :
    Matches m y.store.ledger v ∧ v.account = w.account ∧
    (y.store.book c.choice.program a).vault +
      (y.bill.map fun b => total a (charges b)).getD 0 = (c.book c.choice.program a).vault ∧
    (y.bill.map fun b => total a (charges b)).getD 0 ≤ total a e.intent.limits ∧
    v.supply (m.id (c.input.layout.index a)) + RejectionAudit.asset c.input.layout y.output.receipt a =
      w.supply (m.id (c.input.layout.index a)) ∧
    ∀ i, c.input.layout.owner i ≠ c.custody →
      w.amount (m.key (c.input.layout.index a) i) ≤ v.amount (m.key (c.input.layout.index a) i) := by
  obtain ⟨eq,le,burn,other⟩ := SponsorAudit.safe bound a
  have agree : Matches m y.store.ledger v ∧ v.account = w.account := by
    rcases SponsorRejection.split_result bound.done with no | ⟨z,_,_,paid,store,_,_,bill,_⟩
    · rw [rejectedEvents,no.2.2.2] at live
      cases live
      rw [no.1]
      exact ⟨prior,rfl⟩
    · rw [rejectedEvents,bill] at live
      rw [store]
      have done := movement paid.completion.paid bound.limits prior live
      exact ⟨done.matchesEnd,done.accounts⟩
  obtain ⟨last,accounts⟩ := agree
  refine ⟨last,accounts,eq,le,?_,?_⟩
  · rw [last.supply,prior.supply]; exact burn
  · intro i away
    rw [last.balances,prior.balances]; exact other i away

def trace (m : NativeScale.Layout n) (l : Layout n) (xs : List (Row n)) :=
  xs.flatMap fun x => events m l none x.actual

variable {l : Layout n} {ps : List Bytes} {xs : List (Row n)}

theorem replay (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (live : Iroha.replay (trace m l xs) w = .ok v) : Matches m u.ledger v ∧ v.account = w.account := by
  induction ok generalizing w with
  | nil => cases live; exact ⟨prior,rfl⟩
  | @cons s mid u x xs h _ ih =>
    rw [trace,List.flatMap_cons,Iroha.replay_append] at live
    cases first : Iroha.replay (events m l none x.actual) w with
    | error e => simp [first] at live
    | ok next =>
      rw [first] at live
      rw [← h.layout] at first
      have start := movement h.paid h.canonical prior first
      obtain ⟨endState,accounts⟩ := ih start.matchesEnd live
      exact ⟨endState,accounts.trans start.accounts⟩

theorem history (ok : History l ps s xs u) (prior : Matches m s.ledger w)
    (live : Iroha.replay (trace m l xs) w = .ok v)
    (unique : ps.Nodup) {extra : Bytes → Nat} (pool : SponsorPool.Backed l ps extra s)
    (backing : Ledger.Backed s.ledger) (p a : Bytes) (window : SponsorCapacity.Window) :
    SponsorPool.liabilities ps u.book a + extra a ≤ custody m l a v ∧
    (u.book p a).vault + (xs.map (byProgram p a)).sum = (s.book p a).vault ∧
    (u.book p a).spent window = (s.book p a).spent window + (xs.map (counted p a window)).sum ∧
    v.supply (m.id (l.index a)) + (xs.map (destroyed a)).sum = w.supply (m.id (l.index a)) ∧
    ∀ i, i ≠ l.gasPayer → w.amount (m.key (l.index a) i) ≤ v.amount (m.key (l.index a) i) := by
  have final := (replay ok prior live).1
  have floor := (SponsorHistory.backing ok unique pool backing).1 a
  obtain ⟨vault,spent,burn⟩ := SponsorHistory.totals ok p a window
  rw [custody,final.balances,final.supply,prior.supply]
  refine ⟨floor,vault,spent,burn,?_⟩
  intro i away
  rw [final.balances,prior.balances]
  exact SponsorHistory.isolated ok a i away

end SoraSwap.NativeSponsor

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSponsor.movement, `SoraSwap.NativeSponsor.realize,
      `SoraSwap.NativeSponsor.reconcile, `SoraSwap.NativeSponsor.rejected,
      `SoraSwap.NativeSponsor.replay, `SoraSwap.NativeSponsor.history] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked sponsor custody, authorized debits and backed vault history"
