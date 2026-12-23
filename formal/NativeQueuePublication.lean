/- SPDX-License-Identifier: Apache-2.0 -/
import NativeQueueMixed
import SoraSwap.QueueRetired

/-! Reconcile the fee mutex interval with a matching native publication.
Use the holds at writer entry for all settlement obligations, including
transactions concurrently removed from the pending index. -/
namespace SoraSwap.NativeQueuePublication

open SigningFiles (Bytes)
open QueueSnapshot (View Cut Event)
open QueueStore (Store)
open QueueMixed (Entry burned)
open QueueInterval (Settlement)
open QueueLifecycle (Result)
open QueueConsent (Table Wire limit)
open NativeScale (Matches Ready)
open NativeQueueMixed (events Covered matched)
open NativeTransactionFees (wallet)

variable {n : Nat} {m : NativeScale.Layout n} {l : FeeLedger.Layout n}
  {ps : List Bytes} {s t : Store} {xs : List (Entry n)} {ids : List Nat}
  {pre : Cut (SponsorPayment.Store n)} {post : View (SponsorPayment.Store n)}
  {es : List (Event (SponsorPayment.Store n))} {ys : List Result}
  {w v : Iroha.Ledger} {r : FeeFunding.Reserve n}

def Released (t : Store) (xs : List (Entry n)) :=
  ∀ i ∈ xs.map QueueMixed.id, i ∉ QueueRows.ids t.live

theorem released (ok : Settlement l ps pre post ids s t es ys xs) :
    (xs.map QueueMixed.id).Nodup ∧ Released t xs :=
  ⟨QueueMixed.distinct ok.batch,fun _ mem => QueueInterval.gone ok.span (ok.includes _ mem)⟩

theorem custody (ok : Settlement l ps pre post ids s t es ys xs)
    (unique : ps.Nodup) (prior : Matches m pre.value.world.ledger w)
    (start : Covered m l ps s pre.value.world w r)
    (live : Iroha.replay (events m xs) w = .ok v) :
    Matches m post.world.ledger v ∧ Covered m l ps t post.world v r ∧
    v.account = w.account ∧ ∀ a,
      v.supply (m.id (l.index a)) + (xs.map (burned a)).sum = w.supply (m.id (l.index a)) := by
  obtain ⟨final,accounts⟩ := NativeTransactionFees.batch prior (QueueReplay.reconstruct ok.batch) live
  have funded := QueueInterval.custody ok unique ((matched prior).mp start)
  refine ⟨final,(matched final).mpr funded,accounts,fun a => ?_⟩
  rw [final.supply,prior.supply]
  exact QueueMixed.supply ok.batch a

theorem realize (ok : Settlement l ps pre post ids s t es ys xs)
    (unique : ps.Nodup) (prior : Matches m pre.value.world.ledger w)
    (start : Covered m l ps s pre.value.world w r)
    (safe : LedgerScale.Safe m.scale pre.value.world.ledger)
    (aligned : ∀ o ∈ QueueReplay.trace xs, LedgerScale.Aligned m.scale o)
    (ready : ∀ o ∈ QueueReplay.trace xs, Ready m w o) :
    LedgerScale.Safe m.scale post.world.ledger ∧ Released t xs ∧ QueueStore.Valid t ∧
    ∃ v, Iroha.replay (events m xs) w = .ok v ∧ Matches m post.world.ledger v ∧
      v.account = w.account ∧ Covered m l ps t post.world v r := by
  obtain ⟨endSafe,v,live,final,accounts,_⟩ :=
    NativeQueueMixed.realize ok.batch ok.span.start.1 unique prior start safe aligned ready
  exact ⟨endSafe,(released ok).2,(QueueInterval.stable ok.span).1,v,live,final,accounts,
    (custody ok unique prior start live).2.1⟩

theorem user {book : Table} {rank : Wire → Nat} {who : Bytes}
    (ok : Settlement l ps pre post ids s t es ys xs) (unique : ps.Nodup)
    (check : ∀ e ∈ xs, QueueConsent.Matches rank book e)
    (prior : Matches m pre.value.world.ledger w) (live : Iroha.replay (events m xs) w = .ok v)
    (other : l.owner l.gasPayer ≠ who) (a : Bytes) :
    Released t xs ∧ (xs.map QueueMixed.id).Nodup ∧
    wallet m l who a w + (xs.map (QueueUsers.income l who a)).sum ≤
      wallet m l who a v + (xs.map (limit book who a)).sum :=
  ⟨(released ok).2,(released ok).1,NativeQueueMixed.user ok.batch unique check prior live other a⟩

end SoraSwap.NativeQueuePublication

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeQueuePublication.released, `SoraSwap.NativeQueuePublication.custody,
      `SoraSwap.NativeQueuePublication.realize, `SoraSwap.NativeQueuePublication.user] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked native publication against the opening holds and concurrent cleanup."
