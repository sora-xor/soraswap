/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QueueRetired
import SoraSwap.QueueInterference
import SoraSwap.QueueOverlapCases

/-! Small executions, including the boundary of the freshness result.
The State-only refresh is an explicit model input. It is not a claim
that the host permits an arbitrary debit in an empty block. -/
namespace SoraSwap.QueueSchedule

open QueueSnapshot (View Cut Job Event next)
open QueueGate (Machine Run observe)
open QueueStore (Store empty reserve release)
open QueueLifecycle (Result clear)
open QueueOverlapCases (pending funds closed entries mixed20)

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

def before : Cut Nat := ⟨0,⟨10,10,fun _ => false⟩⟩
def lower : View Nat := ⟨11,4,fun _ => false⟩
def job : Job Nat := ⟨9,fun v => ⟨[(.authority [1] 0,6)],fun _ => v.world⟩⟩
def inserted := QueueStore.insert empty job.id (job.price before.value).charges
def start : Machine Nat := ⟨.idle before,empty⟩
def history : List (Event Nat) :=
  [.silent,.refresh lower,.silent,.silent,.enqueue job before true,.silent]
def results : List Result := [.skipped,.skipped,.skipped,.skipped,.queued,.skipped]
def finish : Machine Nat := ⟨.idle (next before lower),inserted⟩

theorem view : QueueSnapshot.Captured before before :=
  QueueSnapshot.immediate ⟨by unfold QueueClock.valid; decide +kernel,by decide +kernel⟩

theorem held : reserve empty job.id (job.price before.value) = some inserted := by
  rw [QueueStore.reserve,ite_eq_left (by decide +kernel)]
  rfl

theorem stale : Run start history results finish :=
  .cons (.view view) (.cons (.refresh (.lane (by decide +kernel)))
    (.cons (.lock rfl) (.cons (.reserveFee held) (.cons .insert (.cons .unlock (.nil _))))))

theorem changed :
    QueueAtomic.replay (observe start) history = (observe finish,results) ∧
    (QueueFresh.replay (observe start) history).2 =
      [.skipped,.skipped,.skipped,.skipped,.refused,.skipped] ∧
    ¬ QueueFresh.compatible (observe start) history := by
  have ok : QueueOwnership.Good start :=
    QueueOwnership.initial ⟨by unfold QueueClock.valid; decide +kernel,by decide +kernel⟩ QueueStore.initial
  have actual : (QueueFresh.replay (observe start) history).2 =
      [.skipped,.skipped,.skipped,.skipped,.refused,.skipped] := by decide +kernel
  refine ⟨QueueAtomic.linear stale ok,actual,fun compatible => ?_⟩
  rw [QueueFresh.live stale ok compatible] at actual
  contradiction

theorem rollback :
    Run start [.silent,.silent,.silent,.enqueue job before false,.silent]
      [.skipped,.skipped,.skipped,.conflict,.skipped] ⟨.idle before,release inserted 9⟩ ∧
    (release inserted 9).live = empty.live ∧
    ¬ QueueGate.pendingAllowed (.hold before before job empty) := by
  exact ⟨.cons (.view view) (.cons (.lock rfl) (.cons (.reserveFee held)
    (.cons .conflict (.cons .unlock (.nil _))))),
    (QueueStore.rollback QueueStore.initial held).2.1,id⟩

def opening : Cut (SponsorPayment.Store 2) := ⟨10,⟨5,funds 20,fun _ => false⟩⟩
def closing : View (SponsorPayment.Store 2) :=
  ⟨6,closed 20 (.inr rfl),fun i => [3,7,17].contains i⟩
def hashes := [3,7,17]
def resident := (pending 20).1
def schedule : List (Event (SponsorPayment.Store 2)) :=
  [.silent,.release 7,.silent,.publish closing hashes,.release 7,.silent,.silent]
def outputs : List Result :=
  [.skipped,.retired,.skipped,.retired,.retired,.skipped,.skipped]
def remaining := release (clear (release resident 7) hashes) 7

theorem overlap :
    QueueInterval.Settlement FeeCases.layout [[2]] opening closing hashes resident remaining
      schedule outputs (entries 20) := by
  refine ⟨⟨?_,?_,?_⟩,mixed20,?_⟩
  · exact ⟨QueueOverlapCases.valid 20,⟨by unfold QueueClock.valid; decide +kernel,by decide +kernel⟩,
      by decide +kernel,by decide +kernel⟩
  · exact .cons .membership (.cons (.cleanup trivial) (.cons .install
      (.cons .sweep (.cons (.cleanup trivial) (.cons .tip (.cons .close (.nil _)))))))
  · exact .wait (.clean (.wait (.sweep (.clean (.wait (.wait .done))))))
  · intro i mem
    simp [entries,QueueMixed.id,QueueOverlapCases.accountRow] at mem
    simp [hashes]
    omega

theorem protected_after_cleanup :
    QueueBacking.Covers FeeCases.layout [[2]] remaining closing.world (fun _ _ => 0) ∧
    remaining.live = [] ∧ QueueWindow.journals schedule = [(closing,hashes)] := by
  refine ⟨QueueInterval.custody overlap (by decide +kernel) QueueOverlapCases.initial,?_,rfl⟩
  have two : resident.live = [(3,QueueOverlapCases.program.charges),
      (7,(QueueOverlapCases.direct 20).charges)] := by decide +kernel
  rw [(QueueCleanup.retirement overlap.span.trace overlap.span.start overlap.span.window).2.1,
    QueueCleanup.rows,QueueCleanup.rows,two]
  rfl

end SoraSwap.QueueSchedule
