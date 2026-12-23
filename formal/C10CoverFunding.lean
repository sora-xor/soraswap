/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverJournal
import C10CoverModel

/-! One signed fund_reserve request, its concrete compiled guest, and
the ledger postconditions for every opening two-account state. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest payment observation)
open GuestChildren (env)
open IdentifierSamples (profile)
open Ledger (State Admit)
open NativeOwnerRules (bigEndian owner)
open SignedExample (pk)
open NativeC10User (localCheck packets verify)
open MultiSigner (events ledger)
open CodeC10ArgumentSelection (start)

set_option maxRecDepth 6000
set_option Elab.async false
set_option maxHeartbeats 1200000

theorem exposedCredential {p : SignerTimeline.Population} {xs : List (SignerTimeline.Event p)}
    (leak : ∃ k, .exposeKey k ∈ xs ∨ .exposePassword k ∈ xs) : localCheck xs = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have safe := (NativeC10User.security accepted).2 xs.length
  obtain ⟨k,key|password⟩ := leak
  · apply safe (.key k) rfl
    exact SharedObserver.key.mpr ⟨k,rfl,by simpa using key⟩
  · apply safe (.password k) rfl
    exact SharedObserver.password.mpr (by simpa using password)

theorem credentialTests (k : Nat) :
    localCheck [sent,.exposeKey k] = false ∧ localCheck [.exposePassword k,sent] = false :=
  ⟨exposedCredential ⟨k,.inl (by simp)⟩,exposedCredential ⟨k,.inr (by simp)⟩⟩

theorem signatureBound :
    EdDelivery.Bound delivery.sent (SignatureEncoding.encode inner) := by
  obtain ⟨sig,h⟩ := BrowserSubmission.submitted delivery
  have attachedSig := h.evidence.signature
  cases Option.some.inj (attachedSig.symm.trans attached)
  exact (NativeC10User.browser (p := users) (id := 0) localOK publicOK
    (delivery := delivery) List.mem_cons_self h rfl).1

variable {allow : Admit 2} {s t : State 2}

theorem postedLedger (ok : Ledger.run allow s [payment.op] = some t) :
    ledger s (steps allow) = t := by
  change (Ledger.run allow s [payment.op]).getD s = t
  rw [ok]; rfl

structure Signed (allow : Admit 2) (s t : State 2) : Prop where
  artifact : CallArtifact.code image = code
  bound : EdDelivery.Bound delivery.sent (SignatureEncoding.encode inner)
  credentials : localCheck (events (steps allow)) = true
  signatures : verify (packets bigEndian (owner bigEndian pk) (events (steps allow))) = true
  protectedAll : EdObserver.Protected (events (steps allow))
  hidden : ∀ j item, CredentialGuard.Contains users CredentialGuard.allUsers item →
    ¬ SharedObserver.Before (events (steps allow)) j item
  authorized : PostedHistory.Approved config (PostedHistory.batch (invoke allow)) approval
  request : PayloadBinding.inspect profile chain delivery ticket image = true
  path : AssetPath.Runs ticket.signature.root rule.body (model.word ticket)
  operands : AssetAlignment.align AssetBindings.all resolution ticket (model.word ticket)
    [payment.op] = true
  quantity : WriterAmounts.quantity directory 0 accepted "amount" =
    some (LedgerScale.amount payment.op.action)
  approvalReview : config.approvals.all (AssetAlignment.review config.network config.users
    AssetSignatures.all config.resolve model.table model.functions model.word) = true
  source : ∃ b, AssetBinding.bind model.functions site = some b ∧
    AmountCoverage.source ticket.signature b = .signed ∧
    WriterAmounts.Explained config model approval accepted b [payment.op] 0 payment.op
  start : CodeC10ArgumentSelection.start profile chain directory seed s (steps allow) = some guest
  launch : CodeC10ArgumentPayment.Paid profile chain seed guest
    ((trace s allow model).record [host observation]) (invoke allow) approval accepted delivery
  run : CodeC10ChildTree.run env 1 guest [] = some output
  observed : CodeC10ChildJournal.compare output.principals [observation] = true
  decoded : CodeC10PrincipalFrame.issue GuestCover.ctx GuestCover.actual GuestCover.event.window =
    some payment
  ops : CodeC10Exposure.ops ((trace s allow model).record [host observation]) = [payment.op]
  price : NativeC10PriceReceipt.verify profile env 1 [] [] [] [reading] chain (trace s allow model)
    [host observation] (some pair) = some ((pair,[]),[charge])
  post : ledger s (steps allow) = t
  effects : Ensures allow s t
  settlement : ∃ out, GuestCover.settle allow s = some out ∧ out.ledger = t ∧ out.charges = [180] ∧
    CodeC10PriceReceipt.cost out.charges [] [] ≤ guest.ctx.gas

theorem confirmed (ok : Ledger.run allow s [payment.op] = some t) : Signed allow s t :=
  ⟨artifact,signatureBound,localOK,publicOK,(NativeC10User.security localOK).1,
    (NativeC10User.security localOK).2,approved allow,inspected,route,aligned,amount,
    checkedApproval,explained,launched ok,
    approvedPayment model rfl ok observation,tree,GuestCover.compared,GuestCover.paid,
    ordered model observation ok,priced GuestCover.kind model ok,postedLedger ok,ensures ok,
    GuestCover.settlement ok⟩

theorem signedIff : Signed allow s t ↔ Ensures allow s t :=
  ⟨fun h => h.effects,fun h => confirmed (CoverPayment.exact.mpr h)⟩

theorem paidReceipt : Signed authorize opening closing := confirmed paid

def Denied (allow : Admit 2) (s : State 2) : Prop :=
  start profile chain directory seed s (steps allow) = none ∧
  ledger s (steps allow) = s ∧ GuestCover.settle allow s = none ∧
  ∀ t, ¬ Signed allow s t

theorem denied (bad : Ledger.run allow s [payment.op] = none) : Denied allow s := by
  refine ⟨(declined bad).1,(declined bad).2,GuestCover.refusal bad,?_⟩
  intro t h
  cases bad.symm.trans (CoverPayment.exact.mpr h.effects)

theorem deniedIff : Denied allow s ↔
    allow s payment.op = false ∨ s.policy 7 = .absent ∨ s.balance 7 0 < GuestPrincipal.quantity := by
  rw [← failure]
  refine ⟨fun no => ?_,denied⟩
  cases run : Ledger.run allow s [payment.op] with
  | none => rfl
  | some t => exact False.elim (no.2.2.2 t (confirmed run))

theorem negativeReceipts : Denied authorize short ∧ Denied (fun _ _ => false) opening :=
  ⟨denied shortfall,denied refused⟩

open Lean in
run_elab do
  for name in #[`CoverPayment.signedIff, `CoverPayment.paidReceipt,
      `CoverPayment.deniedIff, `CoverPayment.negativeReceipts, `CoverPayment.credentialTests,
      `CoverPayment.nativePriced, `CoverPayment.nativeRejected, `GuestCover.protectedByte,
      `GuestCover.incorrect, `GuestCover.rejected] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
