/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFeeQueue
import SoraSwap.QueueReplay
import SoraSwap.QueueFunding
import SoraSwap.QueueUsers

/-! Direct and sponsored fees retire against one native ledger. Match
all slots, including the case where a payer is also the custody slot. -/
namespace SoraSwap.NativeQueueMixed

open SigningFiles (Bytes)
open QueueMixed (Batch Entry publish burned)
open QueueBacking (required gain)
open QueueReplay (trace)
open NativeScale (Matches Ready)

variable {n : Nat} {m : NativeScale.Layout n} {l : FeeLedger.Layout n} {ps : List Bytes}
  {b c : SponsorPayment.Store n} {xs : List (Entry n)} {s : QueueStore.Store}
  {w v : Iroha.Ledger} {r : FeeFunding.Reserve n}

def events (m : NativeScale.Layout n) (xs : List (Entry n)) := (trace xs).map m.event

def Covered (m : NativeScale.Layout n) (l : FeeLedger.Layout n) (ps : List Bytes)
    (s : QueueStore.Store) (b : SponsorPayment.Store n) (w : Iroha.Ledger) (r : FeeFunding.Reserve n) :=
  ∀ a i, required l ps s b a i + r a i ≤ w.amount (m.key (l.index a) i)

theorem matched (prior : Matches m b.ledger w) :
    Covered m l ps s b w r ↔ QueueBacking.Covers l ps s b r := by
  simp only [Covered,QueueBacking.Covers,prior.balances]

theorem reconciliation (ok : Batch l ps s b xs c) (valid : QueueStore.Valid s)
    (unique : ps.Nodup) (prior : Matches m b.ledger w)
    (live : Iroha.replay (events m xs) w = .ok v) (a : Bytes) (i : Fin n) :
    v.account = w.account ∧
    v.amount (m.key (l.index a) i) + required l ps s b a i =
      w.amount (m.key (l.index a) i) + required l ps (publish s xs) c a i + (xs.map (gain a i)).sum ∧
    v.supply (m.id (l.index a)) + (xs.map (burned a)).sum = w.supply (m.id (l.index a)) := by
  obtain ⟨final,accounts⟩ := NativeTransactionFees.batch prior (QueueReplay.reconstruct ok) live
  rw [final.balances,prior.balances,final.supply,prior.supply]
  exact ⟨accounts,QueueBacking.surplus ok valid unique a i,QueueMixed.supply ok a⟩

theorem realize (ok : Batch l ps s b xs c) (valid : QueueStore.Valid s)
    (unique : ps.Nodup) (prior : Matches m b.ledger w) (start : Covered m l ps s b w r)
    (safe : LedgerScale.Safe m.scale b.ledger)
    (aligned : ∀ o ∈ trace xs, LedgerScale.Aligned m.scale o)
    (ready : ∀ o ∈ trace xs, Ready m w o) :
    LedgerScale.Safe m.scale c.ledger ∧ ∃ v, Iroha.replay (events m xs) w = .ok v ∧
      Matches m c.ledger v ∧ v.account = w.account ∧ Covered m l ps (publish s xs) c v r := by
  obtain ⟨checked,done⟩ := QueueReplay.scale ok safe aligned
  obtain ⟨v,live,final,accounts⟩ := NativeScale.batch prior safe ready checked
  have funded := QueueBacking.preserved ok valid unique ((matched prior).mp start)
  exact ⟨done,v,live,final,accounts,(matched final).mpr funded⟩

theorem admitted {j : Nat} {q : QueueStore.Quote}
    (valid : QueueStore.Valid s) (unique : ps.Nodup)
    (prior : Matches m b.ledger w) (start : Covered m l ps s b w r)
    (pass : QueueFunding.approve s j q (QueueFunding.free l ps s b r) = true) :
    ∃ t, QueueStore.reserve s j q = some t ∧ Covered m l ps t b w r ∧
      ∀ (ys : List (Entry n)) (d : SponsorPayment.Store n) (u : Iroha.Ledger),
        Batch l ps t b ys d → Iroha.replay (events m ys) w = .ok u →
        Covered m l ps (publish t ys) d u r := by
  obtain ⟨t,queued,_,funded⟩ := (QueueFunding.admission valid ((matched prior).mp start)).mp pass
  refine ⟨t,queued,(matched prior).mpr funded,?_⟩
  intro ys d u batch live
  have final := (NativeTransactionFees.batch prior (QueueReplay.reconstruct batch) live).1
  exact (matched final).mpr
    (QueueBacking.preserved batch (QueueStore.posted valid queued).1 unique funded)

open NativeTransactionFees (wallet)
open QueueUsers (income claims charge)
open QueueConsent (Table Wire limit)

theorem statement {book : Table} {rank : Wire → Nat}
    (ok : Batch l ps s b xs c) (unique : ps.Nodup)
    (check : ∀ e ∈ xs, QueueConsent.Matches rank book e)
    (prior : Matches m b.ledger w) (live : Iroha.replay (events m xs) w = .ok v) (who a : Bytes) :
    wallet m l who a v + claims l ps who a b + (xs.map (charge l who a)).sum =
      wallet m l who a w + claims l ps who a c + (xs.map (income l who a)).sum ∧
    (xs.map (charge l who a)).sum ≤ (xs.map (limit book who a)).sum ∧
    (xs.map QueueMixed.id).Nodup := by
  have final := (NativeTransactionFees.batch prior (QueueReplay.reconstruct ok) live).1
  simp only [wallet,final.balances,prior.balances]
  exact QueueUsers.statement ok unique check who a

theorem user {book : Table} {rank : Wire → Nat} {who : Bytes}
    (ok : Batch l ps s b xs c) (unique : ps.Nodup)
    (check : ∀ e ∈ xs, QueueConsent.Matches rank book e)
    (prior : Matches m b.ledger w) (live : Iroha.replay (events m xs) w = .ok v)
    (other : l.owner l.gasPayer ≠ who) (a : Bytes) :
    wallet m l who a w + (xs.map (income l who a)).sum ≤
      wallet m l who a v + (xs.map (limit book who a)).sum := by
  have final := (NativeTransactionFees.batch prior (QueueReplay.reconstruct ok) live).1
  simp only [wallet,final.balances,prior.balances]
  exact QueueUsers.protected_balance ok unique check other a

end SoraSwap.NativeQueueMixed

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeQueueMixed.matched, `SoraSwap.NativeQueueMixed.reconciliation,
      `SoraSwap.NativeQueueMixed.realize, `SoraSwap.NativeQueueMixed.admitted,
      `SoraSwap.NativeQueueMixed.statement, `SoraSwap.NativeQueueMixed.user] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked mixed fee custody and signed charges against native balances."
