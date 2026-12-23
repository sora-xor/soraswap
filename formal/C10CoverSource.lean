/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverFunding

/-! Check the timing and exact permit for this one signed browser call.
The opening balance and host authorization need only permit the transfer. -/
namespace CoverPayment
open SoraSwap
open GuestCover (payment)
open Ledger (Admit State)
open SignerAudit (inputs)
open EffectAudit (accept batches)
open WriterAudit (permits)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem timed (allow : Admit 2) : MultiSigner.Timed config.users (steps allow) := by
  intro l x r split k req tag
  simp [steps,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,rfl,rfl,rfl⟩
  cases tag
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  exact ⟨bound.evidence.route.2.1,(SignerTimeline.request _ 0 accepted).mpr
    (.inr ⟨.browser delivery,List.mem_cons_self,rfl⟩),
    sig,address,contract,method,bound.evidence.signature,
    requested.authority,requested.address,requested.entry,requested.resolver,rfl⟩

private theorem permit (allow : Admit 2) :
    permits config 0 accepted.val = some (invoke allow).inv.ops := by
  obtain ⟨k,req,tag,_,issued⟩ := approved allow
  change some (0,accepted.val) = some (k,req) at tag
  cases tag
  exact AssetPermit.permits_iff.mpr ⟨approval,issued⟩

private theorem singletonAudit {s : State 2} {xs : List (MultiSigner.Step users 2)} {x : MultiSigner.Call 2}
    {req : CanonicalRequest.Accepted}
    (valid : MultiSigner.Timed config.users xs)
    (one : batches s (inputs xs) = [x]) (tag : x.tag = some (0,req))
    (seen : inputs xs = [.release 0 req.val true,.invoke x])
    (paid : permits config 0 req.val = some x.inv.ops) :
    accept config.users s xs (permits config) = true := by
  have good := (SignerAudit.accept_iff ..).mpr valid
  rw [accept,EffectAudit.replay,SignerAudit.replay_eq,good,one]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_self,decide_true,Bool.true_and,List.all_cons,List.all_nil,Bool.and_true,
    EffectAudit.permitted,tag,seen,SpendAudit.unexposed,SpendAudit.consistent,ite_true,paid]
  let a := req.val
  change decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
    a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce) = true
  simp

theorem effects {allow : Admit 2} {s t : State 2} (ok : Ledger.run allow s [payment.op] = some t) :
    accept config.users s (steps allow) (permits config) = true := by
  have one : batches s (inputs (steps allow)) = [invoke allow] := by
    change batches s [.invoke (invoke allow)] = _
    rw [batches,show (invoke allow).inv.auth = allow from rfl,
      show (invoke allow).inv.ops = [payment.op] from rfl,ok]
    rfl
  exact singletonAudit (req := accepted) (timed allow) one rfl rfl (permit allow)

theorem audit {table : List AssetPath.Rule} {allow : Admit 2} {s t : State 2}
    (review : WriterAmounts.Review config {model with table})
    (ok : Ledger.run allow s [payment.op] = some t) :
    SourceAudit.Reviewed config {model with table} (fun _ => none) s (steps allow) := by
  refine ⟨review,effects ok,fun _ => rfl,?_⟩
  rw [history,ok]
  rfl

theorem reconstructPayment {table : List AssetPath.Rule} {allow : Admit 2} {s t : State 2}
    (review : WriterAmounts.Review config {model with table})
    (ok : Ledger.run allow s [payment.op] = some t) :
    SourceAudit.reconstruct (SourceAudit.fromModel config {model with table} (fun _ => none))
      [(0,accepted.val)] = some [PostedHistory.batch (invoke allow)] := by
  have recov := SourceAudit.ordered (fun _ h => SourceAudit.occurrence (audit review ok) h)
  rw [history,ok] at recov
  exact recov

end CoverPayment
