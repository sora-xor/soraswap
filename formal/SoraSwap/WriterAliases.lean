/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterKeyExamples

/-! Two profiles share a secret and both release the identical browser
    request. Profile one sends it first. The posted deposit selects zero. -/
namespace SoraSwap.WriterAliases
open PermitFunding (people)
open DlmmAuditExamples (before history deposit delivery policy approval accepted picked released)
open LiquidityPostedExamples (opening funded)
open WriterAudit (permits)
open MultiSigner (Step events)
open SignerAudit (inputs)
open PostedHistory (posted batch)
open CanonicalRequest (signed)

def first : Step people 3 := .observe (.send 1 (.browser delivery))
def front := first :: before
def both := first :: history

private theorem locate {l r : List (Step people 3)} {x : MultiSigner.Call 3}
    (split : both = l ++ .invoke x :: r) : l = front ∧ x = deposit ∧ r = [] := by
  simp [both,history,before,first,List.cons_eq_append_iff] at split
  grind [front,before,first]

theorem timed : MultiSigner.Timed policy.users both := by
  intro l x r split k req tag
  obtain ⟨rfl,rfl,rfl⟩ := locate split
  cases tag
  obtain ⟨path,_,evidence⟩ := DlmmAuditExamples.timed before deposit [] rfl 0 accepted rfl
  exact ⟨path,(SignerTimeline.request _ 0 accepted).mpr
    (.inr ⟨.browser delivery,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩),evidence⟩

theorem checked :
    SharedSafety.accept policy.users opening both (permits policy) = true := by
  have one : EffectAudit.batches opening (inputs both) = [deposit] := rfl
  have seen : inputs both = [.release 1 accepted.val true,.release 0 accepted.val true,.invoke deposit] := rfl
  have tag : deposit.tag = some (0,accepted) := rfl
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · rw [SharedCheck.accepted,posted,one,seen,List.map_singleton]
    refine SharedCheck.check_iff.mpr ⟨?_,by simp,by simp⟩
    intro b mem
    obtain rfl := List.mem_singleton.mp mem
    refine ⟨0,accepted.val,by simp [batch,tag],by simp,?_⟩
    intro j req browser hit _ _
    simp at hit
    exact hit.elim (fun h => ⟨h.2.2,h.2.1⟩) (fun h => ⟨h.2.2,h.2.1⟩)
  have valid := (SignerAudit.accept_iff ..).mpr timed
  have permit : permits policy 0 accepted.val = some deposit.inv.ops := by
    obtain ⟨k,req,h,_,issued⟩ := PostedHistory.lookup_iff.mp picked
    change some (0,accepted.val) = some (k,req) at h
    cases h
    exact AssetPermit.permits_iff.mpr ⟨approval,issued⟩
  rw [EffectAudit.accept,EffectAudit.replay,SignerAudit.replay_eq,valid,one]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,and_self,decide_true,Bool.true_and,List.all_cons,List.all_nil,Bool.and_true,
    EffectAudit.permitted,tag,seen,SpendAudit.unexposed,SpendAudit.consistent,Nat.one_ne_zero,
    false_and,ite_false,ite_true,permit]
  let a := accepted.val
  change decide (a.network = a.network ∧ a.method = a.method ∧ a.path = a.path ∧
    a.pairs = a.pairs ∧ a.body = a.body ∧ a.timestamp = a.timestamp ∧ a.nonce = a.nonce) = true
  simp

theorem earliest {j : Nat} {msg : BrowserSubmission.Delivery (people.context j)}
    (early : SharedSafety.Earliest front 0 accepted j msg) : j = 1 ∧ msg = delivery := by
  obtain ⟨_,left,right,log,when⟩ := early
  have known : SharedObserver.Before (events front) 1
      (.signature 0 (signed (people.sha 0) accepted.val)) :=
    (SharedObserver.shared_request _ _).mpr
      (.inr ⟨1,rfl,.browser delivery,List.mem_cons_self,rfl⟩)
  have zero : left.length < 1 := (when 1).mp known
  have eq : left = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst left
  have event : SignerTimeline.Event.send (p := people) 1 (.browser delivery) =
      .send j (.browser msg) := (List.cons.inj log).1
  cases event
  exact ⟨rfl,rfl⟩

theorem joint :
    deposit.tag = some (0,accepted) ∧ SharedSafety.Protected both 0 ∧
    SharedSafety.Earliest front 0 accepted 1 delivery ∧
    WriterKey.Signed (p := people) policy.users 0 accepted (WriterBody.input approval.ticket)
      1 delivery := by
  have directory : SharedSafety.Coherent (events both) := fun _ _ _ _ _ => rfl
  obtain ⟨k,req,tag,_,_,secure⟩ := SharedSafety.atCall (l := front) (x := deposit) (r := [])
    (t := funded.ledger) directory checked rfl rfl (by decide)
  change some (0,accepted) = some (k,req) at tag
  obtain ⟨kEq,rEq⟩ := Prod.mk.inj (Option.some.inj tag)
  subst k req
  obtain ⟨j,msg,early⟩ := secure.first
  obtain ⟨rfl,rfl⟩ := earliest early
  exact ⟨rfl,secure.privateKey,early,WriterKey.signedBy released.1 early.1 rfl⟩

end SoraSwap.WriterAliases
