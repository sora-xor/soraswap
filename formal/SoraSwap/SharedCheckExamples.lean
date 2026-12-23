/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedObserver
import SoraSwap.SharedCheck
import SoraSwap.PermitFunding

/-!
All data come from the synthetic reserve funding example. Indices 0 and 1
use the same credential. The starting balance allows two full transfers.
The shared-credential guard is tested separately from all other audits.
-/
namespace SoraSwap.SharedCheckExamples
open SharedCheck (check accepted compatible Passed)
open SharedObserver (Before Same)
open SignerTimeline (Event)
open SignerAudit (inputs Input)
open MultiSigner (Step Call ledger events)
open PostedHistory (posted batch)
open PermitFunding (people payment)
open SignedFunding (root unit allow)
open BrowserExample (delivery)
open CanonicalRequest (Accepted signed)

def req : Accepted := BrowserFunding.accepted
def entry : AssetAccess.Entry := ⟨root,true,.assetOps,.write .transfer⟩
def pay (i : Nat) : Call 2 := ⟨(PermitFunding.request entry).inv,some (i,req)⟩
def failed := {(pay 1) with inv := {(pay 1).inv with auth := fun _ _ => false}}
def empty := {(pay 1) with inv := {(pay 1).inv with ops := []}}
def opening : Ledger.State 2 :=
  ⟨SignedFunding.start.policy,fun a => if a = 7 then 2*unit else 0,
    fun a i => if a = 7 ∧ i = 0 then 2*unit else 0⟩

theorem backed : Ledger.Backed opening := by
  intro a
  by_cases h : a = 7
  · subst a; decide
  · simp [opening,h]; rfl

def browser (k : Nat) : Event people := .send k (.browser delivery)
def alternate : Event people := .send 1 (.other (.call delivery.sent))
def msg := signed (people.sha 0) req.val

theorem sharing :
    Same people 0 1 ∧
    Before [browser 1] 1 (.signature 0 msg) ∧
    ¬ SignerTimeline.Before [browser 1] 1 (.signature 0 msg) ∧
    ¬ Before [browser 1] 1 (.key 0) := by
  refine ⟨rfl,SharedObserver.shared_request (people.sha 0) req |>.mpr
    (.inr ⟨1,rfl,.browser delivery,List.mem_cons_self,rfl⟩),?_,?_⟩
  · change ¬ SignerIsolation.Known (SignerTimeline.world [browser 1]) (.signature 0 msg)
    rw [msg,SignerTimeline.request _ 0 req]
    simp [browser]
  · rw [SharedObserver.key]
    simp [browser]

theorem exposure :
    let xs : List (Event people) := [browser 1,.exposePassword 1,.exposeKey 1]
    ¬ Before xs 2 (.key 0) ∧ Before xs 2 (.password 1) ∧
    ¬ Before xs 3 (.password 0) ∧ Before xs 3 (.key 0) ∧
    ¬ SignerTimeline.Before xs 3 (.key 0) ∧
    ∀ m, Before xs 3 (.signature 0 m) := by
  simp only [SharedObserver.key,SharedObserver.password,SharedObserver.arbitrary,
    SignerTimeline.Before,SignerIsolation.key_iff]
  refine ⟨?_,?_,?_,⟨1,rfl,?_⟩,?_,⟨1,rfl,?_⟩⟩ <;> simp [browser,SignerTimeline.world]

def retry : List (Step people 2) :=
  [.observe (browser 1),.invoke failed,.invoke empty,.invoke (pay 0)]
def settled := ledger opening retry
def second : List (Step people 2) := [.observe (browser 1),.invoke (pay 1)]
def disclosed : List (Step people 2) := [.observe (.exposeKey 1)]
def unexpected : List (Step people 2) := [.observe alternate]

theorem posting :
    Ledger.run failed.inv.auth opening failed.inv.ops = none ∧
    Ledger.run empty.inv.auth opening empty.inv.ops = some opening ∧
    posted opening retry = [batch (pay 0)] ∧ posted settled second = [batch (pay 1)] ∧
    settled.balance 7 0 = unit ∧ settled.balance 7 1 = unit ∧
    (ledger settled second).balance 7 0 = 0 ∧ (ledger settled second).balance 7 1 = 2 * unit :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accepted_retry : accepted opening retry = true := by
  rw [accepted,posting.2.2.1]
  change check people.verification people.sha
    [.release 1 req.val true,.invoke failed,.invoke empty,.invoke (pay 0)] [batch (pay 0)] = true
  simp [check,SharedCheck.guard,SharedCheck.safe,batch,pay,people]

theorem accepted_second : accepted settled second = true := by
  rw [accepted,posting.2.2.2.1]
  change check people.verification people.sha
    [.release 1 req.val true,.invoke (pay 1)] [batch (pay 1)] = true
  simp [check,SharedCheck.guard,SharedCheck.safe,batch,pay]

theorem browser_only :
    accepted settled disclosed = true ∧ accepted settled unexpected = true ∧
    accepted opening (retry ++ disclosed) = false ∧
    accepted opening (retry ++ unexpected) = false := by
  refine ⟨rfl,rfl,?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro ok
    have member : batch (pay 0) ∈ posted opening (retry ++ disclosed) := by
      rw [PostedHistory.append,posting.2.2.1]
      exact List.mem_cons_self
    exact ((SharedCheck.check_iff.mp ok).details member
      (k := 0) (q := req.val) rfl).1 1 (by
        rw [show inputs (retry ++ disclosed) = inputs retry ++ inputs disclosed by simp [inputs]]
        exact List.mem_append_right _ List.mem_cons_self) rfl
  · apply Bool.eq_false_iff.mpr
    intro ok
    have member : batch (pay 0) ∈ posted opening (retry ++ unexpected) := by
      rw [PostedHistory.append,posting.2.2.1]
      exact List.mem_cons_self
    have hit : Input.release 1 req.val false ∈ inputs (retry ++ unexpected) := by
      rw [show inputs (retry ++ unexpected) = inputs retry ++ inputs unexpected by simp [inputs]]
      exact List.mem_append_right _ List.mem_cons_self
    exact Bool.false_ne_true (((SharedCheck.check_iff.mp ok).details member
      (k := 0) (q := req.val) rfl).2 1 _ false hit rfl rfl).1

theorem cross_window :
    accepted opening retry = true ∧ accepted settled second = true ∧
    ¬ compatible people.verification people.sha (inputs retry) (inputs second) (posted opening retry)
      (posted settled second) ∧ accepted opening (retry ++ second) = false := by
  have incompatible : ¬ compatible people.verification people.sha (inputs retry) (inputs second)
      (posted opening retry) (posted settled second) := by
    intro joined
    rw [posting.2.2.1,posting.2.2.2.1] at joined
    exact joined.2.2.1 _ List.mem_cons_self _ List.mem_cons_self rfl
  exact ⟨accepted_retry,accepted_second,incompatible,Bool.eq_false_iff.mpr
    (fun h => incompatible ((SharedCheck.join opening retry second).mp h).2.2)⟩

def noPayments : List (Step people 2) := [.invoke failed,.invoke empty]

theorem no_slot :
    accepted opening ([.invoke failed,.invoke empty] : List (Step people 2)) = true ∧
    accepted opening (noPayments ++ second) = true := by
  refine ⟨rfl,?_⟩
  apply (SharedCheck.join ..).mpr
  have eq : posted (ledger opening noPayments) second = posted settled second := rfl
  refine ⟨rfl,?_,?_⟩
  · rw [accepted,eq]; exact accepted_second
  · have none : posted opening noPayments = [] := rfl
    rw [none,eq,posting.2.2.2.1]
    exact ⟨rfl,rfl,by simp,by simp⟩

/- Separate the two freshness checks on small public fixtures. The toy
   length-only hash is deliberately noninjective. -/
def small (b : UInt8) : Accepted :=
  ⟨⟨List.replicate 32 51,Submission.post,Submission.callPath,[],[b],1,[65]⟩,
    by simp,by change 10 ∉ Submission.callPath; decide,by simp⟩

def post (k : Nat) (b : UInt8) : PostedHistory.Batch 2 :=
  ⟨root,some (k,(small b).val),[payment]⟩

def changing : SignerAudit.Hashes := fun k _ => [k.toUInt8]

def lengthOnly : SignerAudit.Hashes := fun _ bs => bs.length.toUInt8 :: List.replicate 31 85

theorem distinct_messages :
    let bs := [post 0 7,post 1 8]
    (bs.map (SharedCheck.message people.verification people.sha)).Nodup ∧
    check people.verification people.sha [] bs = true ∧
    BodyHash.digest [7] ≠ BodyHash.digest [8] := by
  decide +kernel

theorem same_message :
    let bs := [post 0 7,post 1 8]
    (bs.map (SharedCheck.request people.verification)).Nodup ∧
    ¬ (bs.map (SharedCheck.message people.verification lengthOnly)).Nodup ∧
    check people.verification lengthOnly [] bs = false := by
  decide +kernel

theorem same_request :
    let bs := [post 0 7,post 1 7]
    ¬ (bs.map (SharedCheck.request people.verification)).Nodup ∧
    (bs.map (SharedCheck.message people.verification changing)).Nodup ∧
    check people.verification changing [] bs = false := by
  decide +kernel

def outsider : SigningBoundary.Seed := ⟨List.replicate 32 147,by simp⟩
def keys : SharedCheck.Keys := fun k => if k = 2 then outsider else people.verification k

theorem release_check :
    check keys lengthOnly [.release 1 (small 8).val true] [post 0 7] = false ∧
    check keys lengthOnly [.release 1 (small 7).val true] [post 0 7] = true ∧
    check keys lengthOnly [.release 1 (small 7).val false] [post 0 7] = false ∧
    check keys lengthOnly [.exposure 1] [post 0 7] = false ∧
    check keys lengthOnly [.exposure 2,.release 2 (small 7).val false] [post 0 7] = true ∧
    check keys lengthOnly [] [post 0 7,post 2 7] = true ∧
    check keys lengthOnly [] [⟨root,none,[payment]⟩] = false := by
  decide +kernel

end SoraSwap.SharedCheckExamples
