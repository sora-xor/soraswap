/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinPublication
import SoraSwap.CodeBinForward

/-!
Relate the signed debit and credit of a changed history entry directly
to the forward cursor loop and the independently replayed quote rows.
The journal and market are fixed. The quote host can vary with signer
settings if both effective asset ticks remain unchanged.
-/
namespace SoraSwap.CodeBinSettlement
open CodeBinEval (Host)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row collect)
open CodeBinPublication (Receipt)
open CodeBinForward (simulate run)
open CodeRouteAttribution (History Source Audited read)
open CodePolicy (Loaded)
open MultiSigner (ledger)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n} {x : Loaded}
  {hash : CodeTargets.Hash} {dir : CodeTargets.Directory} {id : Int}
  {s : Source p n} {e : Host} {t : Trace} {rs : List Row}

def Paid (h : History p n) (s : Source p n) (t : Trace) :=
  let v := h.pool.snapshot s.approval.ticket
  let prior := ledger h.start.ledger s.before
  let q := s.amounts
  run v.pool q.amount q.minimum true = some (q.amount,q.paid) ∧
  simulate v.pool q.amount = some t ∧
  s.settled.balance v.input q.trader + (t.plan.reserves + t.plan.fees) =
    prior.balance v.input q.trader ∧
  s.settled.balance v.output q.trader = prior.balance v.output q.trader + t.plan.output ∧
  q.minimum ≤ t.plan.output ∧
  (∀ c, s.settled.balance c v.router = prior.balance c v.router) ∧
  SharedSafety.Protected h.steps s.approval.ticket.key

theorem payment (image : CodeBinBundle.Checked x.file) (ok : Audited h)
    (sc : CodeBinOffer.Scales e h.pool.terms) (record : Receipt x e h id s t rs) :
    Paid h s t := by
  have proof := record.paid
  obtain ⟨_,_,hit⟩ := CodeBinReceipt.identified image ok sc proof.source
  have accepted : run (h.pool.snapshot s.approval.ticket).pool s.amounts.amount
      s.amounts.minimum true = some (s.amounts.amount,s.amounts.paid) := by
    rw [CodeBinForward.agrees image hit.ready,CodeBinReplay.run,proof.computed.replayed,
      Option.bind_some,proof.computed.matched]
  obtain ⟨result,forward,checked⟩ := CodeBinForward.paid image hit.ready accepted
  have equal := Option.some.inj (checked.replayed.symm.trans proof.computed.replayed)
  subst result
  obtain ⟨_,_,debit,credit,_,minimum,still,_,protectedKey⟩ := proof.source.payment
  unfold Paid
  simp only [proof.input,proof.computed.output]
  exact ⟨accepted,forward,debit,credit,minimum,still,protectedKey⟩

theorem changed (router : CodeRouteBundle.Checked x hash dir) (image : CodeBinBundle.Checked x.file)
    (ok : Audited h) (sc : CodeBinOffer.Scales e h.pool.terms)
    (different : read x h id ≠ CodeRouteMirror.readRow x.file h.base id) :
    ∃ source tr rows, Receipt x e h id source tr rows ∧ Paid h source tr ∧
      ∀ (env : Privacy.Secrets → Host), (∀ j, CodeBinPrivacy.visible e = CodeBinPrivacy.visible (env j)) →
        ∀ j, collect x.file (env j) (h.pool.snapshot source.approval.ticket).pool
          h.start.cache.step tr.visits source.amounts.amount = some rows := by
  obtain ⟨source,tr,rows,record⟩ := CodeBinPublication.changed router image ok sc different
  refine ⟨source,tr,rows,record,payment image ok sc record,?_⟩
  intro env stable j
  rw [← CodeBinTranscript.independent image image (stable j),record.calls]

end SoraSwap.CodeBinSettlement
