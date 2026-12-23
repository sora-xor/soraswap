/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmAudit
import SoraSwap.FarmAllowanceExamples

/-!
Reuse a browser preparation, two synthetic signing results and the
same ledger call. Compare two postings to a posting and a refusal.
-/
namespace SoraSwap.FarmAuditExamples
open FarmTicketExamples
open FarmAllowanceExamples (denied refused repeated replayed timing)
open FarmPostedExamples (opening start manager unit)
open PermitFunding (people)
open EffectAudit (accept batches)
open SignerAudit (inputs)
open WriterAudit (permits)

private theorem permit : permits policy 0 accepted.val = some purchase.inv.ops := by
  obtain ⟨k,req,tag,_,issued⟩ := PostedHistory.lookup_iff.mp picked
  change some (0,accepted.val) = some (k,req) at tag
  cases tag
  exact AssetPermit.permits_iff.mpr ⟨approval,issued⟩

theorem paidOnce :
    accept policy.users opening refused (permits policy) = true := by
  have valid := (SignerAudit.accept_iff ..).mpr timing.2
  have one : batches opening (inputs refused) = [purchase] := rfl
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,valid,one]
  have tag : purchase.tag = some (0,accepted) := rfl
  have seen : inputs refused = [.release 0 accepted.val true,.invoke purchase,.invoke denied] := rfl
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_self,decide_true,Bool.true_and,List.all_cons,List.all_nil,Bool.and_true,
    EffectAudit.permitted,tag,seen,SpendAudit.unexposed,SpendAudit.consistent,ite_true,permit]
  let a := accepted.val
  change decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
    a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce) = true
  simp

theorem replayDenied :
    accept policy.users opening repeated (permits policy) = false := by
  have two : batches opening (inputs repeated) = [purchase,purchase] := rfl
  have bad : ¬ ((batches opening (inputs repeated)).map (EffectAudit.message people.sha)).Nodup := by
    rw [two,List.map_cons,List.map_cons,List.map_nil,List.nodup_cons]
    exact fun h => h.1 List.mem_cons_self
  rw [accept,EffectAudit.replay,decide_eq_false bad,Bool.and_false,Bool.false_and]

theorem signed :
    ∃ a req, PostedHistory.Approved policy (PostedHistory.batch purchase) a ∧
      purchase.tag = some (a.ticket.key,req) ∧
      WriterBody.decode policy.users a.ticket.key req.val.body = some (WriterBody.input a.ticket) ∧
      WriterBody.Released policy.users before a.ticket.key req (WriterBody.input a.ticket) := by
  obtain ⟨a,req,issued,tag,_,_,parsed,source,_⟩ := WriterAudit.released
    (x := purchase) (t := FarmPostedExamples.staked.ledger) (l := before) (r := [.invoke denied])
    paidOnce (fun _ => rfl) rfl rfl (by decide)
  exact ⟨a,req,issued,tag,parsed,source⟩

private theorem sameBudget {p : SignerTimeline.Population} {n : Nat} {xs : List (MultiSigner.Step p n)}
    {t : RequestBook.Ticket} (price : BodyBook.Body → Nat)
    (one : RequestBook.book xs = [t]) (body : BodyBook.book xs = [RequestBook.body t]) :
    RequestBook.limit price xs = ((BodyBook.book xs).map price).sum := by
  rw [RequestBook.limit,one,body]
  rfl

theorem audited :
    RequestBook.book refused = [(0,accepted.val)] ∧
    RequestBook.limit (FarmAllowance.limit policy (manager 7) 0 10) refused = 2 * unit ∧
    WalletBounds.spent start.ledger 0 10 refused ≤
      RequestBook.limit (FarmAllowance.limit policy (manager 7) 0 10) refused ∧
    WalletBounds.spent opening 0 10 repeated = 4 * unit := by
  have once : RequestBook.book refused = [(0,accepted.val)] := rfl
  have body : BodyBook.book refused = [FarmAllowanceExamples.keyBody] := rfl
  have less := FarmAudit.every (w := 0) (l := refused) (r := [])
    (FarmPosted.initial (manager 7) 3) replayed.2 paidOnce (fun _ => rfl) (List.append_nil _).symm (by decide) 10
  refine ⟨once,?_,less.1,rfl⟩
  exact (sameBudget _ once body).trans FarmAllowanceExamples.one.2.1

end SoraSwap.FarmAuditExamples
