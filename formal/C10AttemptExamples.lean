/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptOperation
import C10WireCover

/-! A signed cover payment on the synthetic fixture network. Moving
the same send after the invocation preserves the final log but removes
the signature from the invocation's observed prefix. -/
namespace AttemptExamples
open SoraSwap
open CoverPayment (users delivery sent steps accepted invoke chain authorize opening closing paid)
open WireCover (receipt)
open SignedExample (network)
open WireList (verify project)
open WireTrace (trace)
open MultiSigner (Step events ledger)
open PostedHistory (posted batch)
open PostingWindow (collect)
open EarlierSend (check priorSend)
open AttemptRollback (Same)
set_option Elab.async false

def late : List (Step users 2) := [.invoke (invoke authorize),.observe sent]

def deny : Ledger.Admit 2 := fun _ _ => false

def retry : List (Step users 2) :=
  [.observe sent,.invoke (invoke deny),.invoke (invoke authorize)]

theorem admitted :
    posted opening (steps authorize) = [batch (invoke authorize)] ∧
    collect opening [] (steps authorize) = [([sent],batch (invoke authorize))] ∧
    check opening (steps authorize) [receipt] = true := by
  have one : posted opening (steps authorize) = [batch (invoke authorize)] := by
    rw [CoverPayment.history,paid]
    rfl
  have window : collect opening [] (steps authorize) = [([sent],batch (invoke authorize))] :=
    EarlierValid.single (left := [.observe sent]) (right := []) one rfl paid (by intro h; contradiction)
  have tag : (batch (invoke authorize)).tag = some (0,accepted.val) := rfl
  have prior : priorSend [sent] (batch (invoke authorize)) receipt = true :=
    (EarlierSend.prior_iff tag).mpr ⟨delivery,List.mem_cons_self,rfl,rfl⟩
  refine ⟨one,window,?_⟩
  rw [check,window]
  simpa only [EarlierSend.allBefore,List.length_singleton,decide_true,Bool.true_and,
    List.zip_cons_cons,List.zip_nil_left,List.all_cons,List.all_nil,Bool.and_true] using prior

theorem delayed :
    events late = events (steps authorize) ∧
    posted opening late = posted opening (steps authorize) ∧
    verify chain network (project users) (posted opening late) [receipt] = true ∧
    trace (events late) (posted opening late) [receipt] = true ∧
    check opening late [receipt] = false := by
  have one : posted opening late = [batch (invoke authorize)] := by
    rw [PostedHistory.occurrence (s := opening) (l := []) (r := [.observe sent]) (x := invoke authorize)
      (show late = [] ++ .invoke (invoke authorize) :: [.observe sent] from rfl) paid (by intro h; contradiction)]
    rfl
  have window : collect opening [] late = [([],batch (invoke authorize))] :=
    EarlierValid.single (left := []) (right := [.observe sent]) one rfl paid (by intro h; contradiction)
  rw [one,admitted.1,show events late = events (steps authorize) from rfl,check,window]
  exact ⟨rfl,rfl,(WireCover.approved authorize).1,(WireCover.approved authorize).2,rfl⟩

theorem denied :
    FirstRejection.first deny opening (invoke deny).inv.ops =
      some ⟨0,GuestCover.payment.op,opening⟩ ∧
    Same opening retry (steps authorize) := by
  have bad : FirstRejection.At deny opening (invoke deny).inv.ops 0 GuestCover.payment.op opening :=
    ⟨rfl,rfl,.inl rfl⟩
  refine ⟨FirstRejection.first_iff.mpr bad,?_⟩
  exact AttemptRollback.failed (left := [Step.observe sent]) (right := [.invoke (invoke authorize)])
    (c := invoke deny) bad

theorem retried :
    ledger opening retry = closing ∧
    collect opening [] retry = [([sent],batch (invoke authorize))] ∧
    check opening retry [receipt] = true ∧
    verify chain network (project users) (posted opening retry) [receipt] = true := by
  have same := denied.2
  rw [same.balances,same.timing,EarlierSend.congruent same,same.orders,admitted.1]
  exact ⟨CoverPayment.postedLedger paid,admitted.2.1,admitted.2.2,(WireCover.approved authorize).1⟩

theorem duplicate :
    check opening retry [receipt,receipt] = false ∧
    verify chain network (project users) (posted opening retry) [receipt,receipt] = false := by
  rw [check,retried.2.1,denied.2.orders,admitted.1]
  exact ⟨rfl,WireCover.duplicate authorize⟩

open Lean in
run_elab do
  for name in #[`AttemptExamples.admitted,
      `AttemptExamples.delayed,
      `AttemptExamples.denied,
      `AttemptExamples.retried,
      `AttemptExamples.duplicate] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptExamples
