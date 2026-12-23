/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverInventory

/-! Evaluate each source operand in the isolated scope of the accepted
request. Use the full model for the prediction and recover the same values
from the published strings. -/
namespace CoverPayment
open SoraSwap
open GuestCover (payment observation senderId)
open CodeC10PrincipalChecks (user coin)
open AssetOperands (Operand)
open AssetBinding (Binding)
open PostedHistory (batch posted)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

def inputs := SourceAudit.fromModel config inventory (fun _ => none)
def defaults : SourceScope.Defaults 2 := ⟨inventory.pool ticket,inventory.hub ticket⟩

theorem predicted : CodeJournal.predicted inputs ticket 0 = some payment.op := by
  have seen : batch (invoke authorize) ∈ posted opening (steps authorize) := by
    rw [history,paid]; exact List.mem_cons_self
  obtain ⟨k,q,tag,price,_⟩ := SourceAudit.occurrence (sourceAudit paid) seen
  change some (0,accepted.val) = some (k,q) at tag
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  change SourceBatch.predict inputs ticket.key ticket.request = some [payment.op] at price
  rw [CodeJournal.predicted,price]; rfl

def binding : Binding := (AssetBinding.bind AssetBindings.all site).get (by decide +kernel)

theorem bound : AssetBinding.bind AssetBindings.all site = some binding :=
  (Option.some_get _).symm

private theorem matchOne {ρ : AssetInstruction.Resolution 2} {t : AssetIntent.Ticket}
    {x : Ledger.Op 2} {b : Binding} {a : AssetPath.Site}
    (pass : AssetAlignment.align AssetBindings.all ρ t [a] [x] = true)
    (eq : AssetBinding.bind AssetBindings.all a = some b) :
    CodeReadback.Aligned ρ t b 0 x := by
  have ok := pass
  rw [AssetAlignment.align,AssetAlignment.alignFrom,eq] at ok
  simp only [Bool.and_eq_true,Option.any_some] at ok
  obtain ⟨⟨⟨⟨⟨arg,principal⟩,qty⟩,_⟩,_⟩,_⟩ := ok
  exact ⟨AssetOperands.checked arg,AssetPrincipal.check_iff.mp principal,AmountBinding.check_iff.mp qty⟩

theorem matched : CodeReadback.Aligned resolution ticket binding 0 payment.op :=
  matchOne (a := site) (by rw [← word]; exact aligned) bound

theorem read {k : String} {v : Operand 2} (found : (k,v) ∈ AssetOperands.fields payment.op) :
    CodeJournal.read (CodeScoped.isolate inputs ticket defaults) ticket 0 binding k = some v := by
  have live : 0 < (inputs.model.word ticket).length := by
    change 0 < (model.word ticket).length
    rw [word]; decide
  rw [← CodeScoped.same defaults live]
  exact CodeJournal.predictedField (env := inputs) matched predicted found

theorem writer : observation.card.name = AssetOperands.writer ticket.signature.root binding.calls ∧
    observation.card.ordinal = site.ordinal := by decide +kernel

theorem arguments : binding.write.args =
    [("source","source"),("destination","destination"),("asset_definition","CoverSettlementAsset"),
     ("amount","amount")] := by decide +kernel

def Interpret (source : String → String) :=
  ∀ pair ∈ binding.write.args, ∀ v,
    CodeJournal.read (CodeScoped.isolate inputs ticket defaults) ticket 0 binding pair.1 = some v →
      v.means resolution (source pair.2)

theorem recipient : resolution.account (Identifier.text 369 (user 18)) = some 1 := by
  have distinct : Identifier.text 369 (user 18) ≠ Identifier.text 369 senderId := by
    intro h
    have bad := I105.unique (a := [4,1] ++ List.replicate 48 18)
      (b := AccountHeader.identifier SignedExample.pk.val) (d := 369) (e := 369)
      (by decide) (by decide +kernel) h
    exact (by decide +kernel : _ ≠ _) bad.2
  simp only [resolution,GuestCover.ctx,distinct,↓reduceIte]

theorem interpret {source : String → String}
    (who : source "source" = Identifier.text 369 senderId)
    (dst : source "destination" = Identifier.text 369 (user 18))
    (qty : source "amount" = "0.25")
    (asset : source "CoverSettlementAsset" = Identifier.text 369 coin) :
    Interpret source := by
  intro pair hit v eq
  have forSlot : ∀ w : Operand 2, (pair.1,w) ∈ AssetOperands.fields payment.op →
      w.means resolution (source pair.2) → v.means resolution (source pair.2) := by
    intro w mem h
    exact Option.some.inj ((read mem).symm.trans eq) ▸ h
  rw [arguments] at hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply forSlot (.account 0) (by decide)
    change resolution.account (source "source") = _
    rw [who]; exact sender
  · apply forSlot (.account 1) (by decide)
    change resolution.account (source "destination") = _
    rw [dst]; exact recipient
  · apply forSlot (.asset 7) (by decide)
    change resolution.asset (source "CoverSettlementAsset") = _
    rw [asset]; rfl
  · apply forSlot (.quantity (25*10^26)) (by decide)
    simp only [Operand.means,qty]
    decide +kernel

end CoverPayment
