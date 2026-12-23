/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSponsorVault
import SoraSwap.QueuePool
import SoraSwap.QueuePayers

/-! Carry outstanding reservations through a witnessed fee publication.
The native replay describes the physical movements. The queue is a
separate local index whose entries retire at publication. -/
namespace SoraSwap.NativeFeeQueue

open SigningFiles (Bytes)
open QueueRows (total)
open QueueStore (Valid)
open QueueAuthority (key)
open QueuePayers (spent credit burned)
open QueuePool (demand covered)
open NativeScale (Matches Ready)

variable {n : Nat} {m : NativeScale.Layout n} {l : FeeLedger.Layout n}
  {w v : Iroha.Ledger} {s : QueueStore.Store}
  {b c : Ledger.State n} {xs : List (QueuePayers.Row n)}

def transfers (m : NativeScale.Layout n) (xs : List (QueuePayers.Row n)) :=
  (QueuePayers.trace xs).map m.event

theorem balances (ok : QueuePayers.Batch l s b xs c) (valid : Valid s)
    (prior : Matches m b w) (live : Iroha.replay (transfers m xs) w = .ok v)
    (a : Bytes) (i : Fin n) :
    v.account = w.account ∧
    v.amount (m.key (l.index a) i) + (xs.map (spent a i)).sum =
      w.amount (m.key (l.index a) i) + (xs.map (credit a i)).sum ∧
    v.supply (m.id (l.index a)) + (xs.map (burned a)).sum = w.supply (m.id (l.index a)) ∧
    total (QueuePayers.publish s xs).live (key a i) + (xs.map (spent a i)).sum ≤
      total s.live (key a i) := by
  obtain ⟨final,accounts⟩ := NativeTransactionFees.batch prior (QueuePayers.replay ok) live
  obtain ⟨limit,moved,supply⟩ := QueuePayers.economic ok valid a i
  rw [final.balances,prior.balances,final.supply,prior.supply]
  exact ⟨accounts,moved,supply,limit⟩

theorem account (ok : QueuePayers.Batch l s b xs c) (valid : Valid s)
    (prior : Matches m b w) (live : Iroha.replay (transfers m xs) w = .ok v)
    {a : Bytes} {i : Fin n} {reserve : Nat}
    (start : total s.live (key a i) + reserve ≤ w.amount (m.key (l.index a) i)) :
    total (QueuePayers.publish s xs).live (key a i) + reserve + (xs.map (credit a i)).sum ≤
      v.amount (m.key (l.index a) i) := by
  have result := balances ok valid prior live a i
  omega

variable {ps : List Bytes} {start finish : SponsorPayment.Store n}
  {ys : List (Nat × SponsorHistory.Row n)}

def fees (m : NativeScale.Layout n) (ys : List (Nat × SponsorHistory.Row n)) :=
  NativeSponsorVault.events m (QueuePool.events ys)

theorem sponsored (ok : QueuePublication.Batch l ps s start ys finish)
    (prior : Matches m start.ledger w) (safe : LedgerScale.Safe m.scale start.ledger)
    (aligned : ∀ o ∈ SponsorTrace.trace (QueuePool.events ys), LedgerScale.Aligned m.scale o)
    (ready : ∀ o ∈ SponsorTrace.trace (QueuePool.events ys), Ready m w o) :
    LedgerScale.Safe m.scale finish.ledger ∧
    ∃ v, Iroha.replay (fees m ys) w = .ok v ∧ Matches m finish.ledger v ∧ v.account = w.account :=
  NativeSponsorVault.realize (QueuePool.cycle ok) prior safe aligned ready

theorem custody (ok : QueuePublication.Batch l ps s start ys finish) (valid : Valid s)
    (prior : Matches m start.ledger w) (live : Iroha.replay (fees m ys) w = .ok v)
    (unique : ps.Nodup) {floor : Bytes → Bytes → Nat} {reserve : Bytes → Nat} {a : Bytes}
    (claims : covered ps s floor start a)
    (pool : SponsorPool.Backed l ps reserve start) (backing : Ledger.Backed start.ledger) :
    demand ps (QueuePublication.publish s ys) floor a + reserve a ≤ NativeSponsor.custody m l a v := by
  have final := (NativeSponsorVault.agree (QueuePool.cycle ok) prior live).1
  rw [NativeSponsor.custody,final.balances]
  exact QueuePool.physical ok valid unique pool backing claims

end SoraSwap.NativeFeeQueue

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeFeeQueue.balances, `SoraSwap.NativeFeeQueue.account,
      `SoraSwap.NativeFeeQueue.sponsored, `SoraSwap.NativeFeeQueue.custody] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked published account and program fees against remaining live holds."
