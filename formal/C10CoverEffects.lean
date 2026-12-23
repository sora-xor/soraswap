/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverReady

/-! Agreement between the transfer observed by the host and the instruction
decoded at the guest cut. The generic queue proof keeps the catalog, byte
measurement and fees arbitrary, including rejection. -/
namespace CoverPayment
open SoraSwap
open GuestCover (guest ctx observation payment mask reader settings)
open CodeC10HostQueue (State Pricing Effect change)
open CodeC10Queue (Catalog Valid rollback push)
open CodeC10GuestJournal (Effects)
open CodeC10PrincipalLedger (Certified)
open CodeC10HostBatch (stage)
open CodeC10PriceSchedule (production)
set_option Elab.async false

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2} {q : State 2}

theorem hostEffects (ok : Ledger.run allow s [payment.op] = some t)
    (valid : Valid change q.queued) (query : Option Catalog) (fees : Pricing 2) :
    Effects (run s allow) [host observation] output.principals q query fees :=
  guestJournal.ordered (xs := [host observation]) (s := q)
    GuestCover.journal.1 (recorded ok).order (checked ok) rfl hostPrepared valid query fees

theorem certified (ok : Ledger.run allow s [payment.op] = some t)
    (valid : Valid change q.queued) (query : Option Catalog) (fees : Pricing 2) :
    Certified ctx 1 guest [] [mask] [host observation] output.principals (run s allow)
      q query fees [settings reader] := by
  have scan := principal GuestCover.kind inventory ok
  simp only [NativeC10PrincipalReceipt.scan,pair,output] at scan
  refine CodeC10PrincipalLedger.certified GuestCover.journal.1 (hostEffects ok valid query fees) ?_
  have fromResolve : CodeC10PrincipalValue.context IdentifierSamples.profile chain
      (run s allow).d.resolve = ctx := by
    simp only [CodeC10PrincipalValue.context,run,NativeC10ChildReceipt.Transcript.record,
      trace,config,resolution,chain,ctx]
  rw [← fromResolve]
  simp only [run,output]
  exact scan

-- The active frame supplies the authority. The ledger debit remains
-- account 0's payment, with no dataspace override.
def stamped : Effect 2 :=
  ⟨⟨1,some ⟨1,1⟩,some 7⟩,.move 7 0 1 GuestPrincipal.quantity .global⟩

theorem hostStage (valid : Valid change q.queued) (query : Option Catalog) (fees : Pricing 2) :
    CodeC10HostBatch.run query fees q [host observation] = stage query fees q [stamped] := by
  have proof := hostEffects paid valid query fees
  have ops : CodeC10Exposure.ops (run opening authorize) = [payment.op] :=
    ordered inventory observation paid
  rw [← proof.live,proof.queue,ops]
  rfl

-- A transfer makes no definition change. Its successful rollback restores
-- even the original marker, including a conservative marker from an older call.
theorem retained {query : Option Catalog} {fees : Pricing 2} {out : State 2} {gs : List Nat}
    (valid : Valid change q.queued)
    (ok : CodeC10HostBatch.run query (production fees) q [host observation] = some (out,gs)) :
    out.queued.items = q.queued.items ++ [stamped] ∧ out.queued.mark = q.queued.mark ∧
    Valid change out.queued ∧ out.meter.refused = false ∧ gs = [180] ∧
    rollback out.queued q.queued.items.length = q.queued := by
  rw [hostStage valid,stage] at ok
  obtain ⟨⟨u,g⟩,placed,sent⟩ := Option.bind_eq_some_iff.mp ok
  change some (u,[g]) = some (out,gs) at sent
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj sent)
  obtain ⟨_,priced,clean,rfl⟩ := CodeC10HostBatch.placed.mp placed
  have gas : g = 180 := (Option.some.inj priced).symm
  refine ⟨rfl,rfl,CodeC10Queue.pushed valid _,clean,by rw [gas],?_⟩
  change rollback ⟨q.queued.items ++ [stamped],q.queued.mark⟩ q.queued.items.length = q.queued
  simp only [rollback,List.take_left,Nat.min_eq_left valid.1]

open GuestPrices (fees queue)

def catalog : Option Catalog := some fun _ => some .global

-- The production schedule supplies gas. The example measures this item
-- at eight bytes, in addition to the 64 bytes of retention overhead.
def queued : State 2 := ⟨⟨[stamped],0⟩,⟨⟨1,72⟩,false⟩⟩

theorem hostRun :
    CodeC10HostBatch.run catalog (production fees) queue [host observation] =
      some (queued,[180]) := by
  rw [hostStage (CodeC10Queue.initial _)]
  rfl

theorem hostRollback :
    rollback queued.queued queue.queued.items.length = queue.queued := rfl

theorem hostSettlement (ok : Ledger.run allow s [payment.op] = some t) :
    GuestCover.settle allow s = some ⟨queued,[180],[payment],t⟩ := by
  have replay := (hostEffects ok (q := queue) (CodeC10Queue.initial _) catalog
    (production fees)).live.trans hostRun
  have window (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence) :
      CodeC10GuestJournal.windows [⟨[],CodeC10GuestCalls.place j v⟩] =
        [CodeC10PrincipalTree.Visit.window ⟨j,v⟩] := rfl
  have one : CodeC10GuestJournal.windows output.principals = [GuestCover.event.window] :=
    window guest GuestCover.visit
  have same : [host observation].map CodeC10GuestQueue.settings = [settings reader] := rfl
  rw [one,same] at replay
  exact CodeC10GuestLedger.accepted.mpr ⟨GuestCover.decoded,rfl,replay,ok⟩

theorem hostRefusal :
    CodeC10HostBatch.run none (production fees) queue [host observation] = none ∧
    CodeC10HostBatch.run (some fun _ => some .restricted) (production fees) queue
      [host observation] = none ∧
    CodeC10HostBatch.run catalog (production fees) queued [host observation] = none := by
  have init : Valid change queue.queued := CodeC10Queue.initial _
  have next : Valid change queued.queued := CodeC10Queue.pushed init stamped
  rw [hostStage init,hostStage init,hostStage next]
  exact ⟨rfl,rfl,rfl⟩

end CoverPayment
