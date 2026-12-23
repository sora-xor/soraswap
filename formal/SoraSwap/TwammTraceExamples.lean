/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammTraceAccounting
import SoraSwap.TwammPaymentsExamples

/-!
Both owners claim against the same custody balance. Project the same four
calls at both IDs, including the other owner's payment between a refund
and a claim. These are witnesses to the postconditions, not a pool quote.
-/
namespace SoraSwap.TwammTraceExamples
open TwammPayments TwammPaymentsExamples

def second : Book 3 2 :=
  { refunded 4 with
    claimed := fun k => if k = 1 then 2 else 0
    balance := fun c a => if c = 1 then (if a = 0 then 4 else if a = 1 then 6 else 0)
      else (refunded 4).balance c a }

def both : Book 3 2 :=
  { second with
    claimed := fun k => if k = 1 then 2 else 4
    balance := fun c a => if c = 1 then (if a = 0 then 0 else if a = 1 then 6 else 4)
      else second.balance c a }

theorem second_paid : Claim (refunded 4) second 1 1 2 := by
  constructor
  all_goals try decide
  · rw [forall_comm]
    intro c
    by_cases h : c = 1
    · subst c; decide
    · simp [second,refunded,traded,booked,TickPublicExamples.first,TickPublicExamples.opening,h]
  · exact fun _ => rfl

theorem first_paid : Claim second both 0 2 4 := by
  constructor
  all_goals try decide
  · rw [forall_comm]
    intro c
    by_cases h : c = 1
    · subst c; decide
    · simp [both,second,refunded,traded,booked,TickPublicExamples.first,TickPublicExamples.opening,h]
  · exact fun _ => rfl

theorem scan (k : Fin 2) : Step k booked traded 0 0 :=
  .tick TickPublicExamples.partial_fill ⟨by decide,by decide⟩

theorem interleaved :
    Trace 0 booked both 4 4 ∧ Trace 1 booked both 0 2 ∧
    both.balance 1 0 = 0 ∧ both.unclaimed 0 = 0 ∧ both.unclaimed 1 = 0 := by
  have calls (k : Fin 2) := (((Trace.start.next (scan k)).next
    (.close (.cancel 2 cancel))).next (.claim second_paid)).next (.claim first_paid)
  exact ⟨calls 0,calls 1,rfl,rfl,rfl⟩

theorem whole_book : TickPublic.Accounted both.toView := by
  have opening : TickPublic.Accounted initial.toView := by constructor <;> decide
  exact interleaved.1.accounted ((Step.schedule (k := 0) schedule).accounted opening)

theorem actual_payment : Payment second both booked.custody 2 (booked.outCoin 0) 4 := by
  have prior := ((Trace.start.next (scan 0)).next (.close (.cancel 2 cancel))).next
    (.claim second_paid)
  exact (prior.next_payments schedule.escrowed.2.1 (.claim first_paid)).2.1 (by decide)

theorem no_more {t : Book 3 2} {r p : Int} (calls : Trace 0 both t r p)
    (valid : 0 ≤ t.remaining 0) : r = 0 ∧ p = 0 := by
  have prior := ((Trace.start.next (scan 0)).next (.close (.cancel 2 cancel))).next
    (.claim second_paid)
  have unique := schedule.single_claim prior first_paid calls valid
  have done := unique.2.2.2.2
  exact ⟨done.1,done.2.1⟩

theorem rejects_live_claim {t : Book 3 2} {x : Fin 3} {q : Int} :
    ¬ Claim traded t 0 x q := by
  intro claim
  have wrong : (4 : Int) = 0 := schedule.exhausted (.next .start (scan 0)) claim (by decide)
  contradiction

theorem rejects_changed_custody :
    ¬ TickConfig booked { traded with custody := 1 } := by
  intro config
  have wrong : (1 : Fin 3) = 0 := config.config.1.1
  contradiction

theorem rejects_understatement (calls : Trace 0 booked both 4 2) : False := by
  have h := schedule.account calls
  have paid : both.claimed 0 = 4 := rfl
  omega

end SoraSwap.TwammTraceExamples
