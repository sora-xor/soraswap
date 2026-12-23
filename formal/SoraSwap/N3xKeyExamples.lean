/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xAuditExamples
import SoraSwap.SharedSafety
import SoraSwap.WriterKey
import SoraSwap.KeyContinuityExamples

/-!
Check the n3x example across signing profiles. All profiles in this
fixture use the same synthetic key pair. The observed sends are from
profile zero, with one distinct nonce per action. Each payment's first
matching send uses the configuration read by both modeled clients.
-/
namespace SoraSwap.N3xKeyExamples

open N3xAuditExamples (policy history delivery accepted invoke action tagged projected ok sameRoute
  selected approval)
open N3xIntent (Route)
open N3xIntentExamples (opening mintedLedger burnedLedger paidLedger)
open PermitFunding (people)
open KeyContinuityExamples (decode file key frozen stage emittedKey)
open PostedHistory (posted batch)
open MultiSigner (Step events ledger)
open SignerAudit (inputs)
open BrowserSubmission (Delivery)

theorem coherent : SharedSafety.Coherent (events history) :=
  fun _ _ _ _ _ => rfl

private theorem safe (r q : Route) :
    SharedCheck.safe (n := 3) people.verification people.sha 0 (accepted r).val
      (.release 0 (accepted q).val true) = true := by
  rw [SharedCheck.safe]
  split
  · rename_i eq
    have same := sameRoute (r := q) (q := r) eq.2
    subst q
    simp
  rfl

private theorem test {ys : List (SignerAudit.Input 3)} {b : PostedHistory.Batch 3} {k : Nat} {req : CanonicalRequest.Request}
    (tag : b.tag = some (k,req))
    (pass : ys.all (SharedCheck.safe people.verification people.sha k req) = true) :
    SharedCheck.guard people.verification people.sha ys b = true := by
  rw [SharedCheck.guard,tag]
  exact pass

private theorem allInputs (f : SignerAudit.Input 3 → Bool)
    (released : ∀ q, f (.release 0 (accepted q).val true) = true)
    (used : ∀ q, f (.invoke (invoke q)) = true) : (inputs history).all f = true := by
  have seen : inputs history =
      [.release 0 (accepted .deposit).val true,.invoke (invoke .deposit),
       .release 0 (accepted .burn).val true,.invoke (invoke .burn),
       .release 0 (accepted .claim).val true,.invoke (invoke .claim)] := rfl
  rw [seen]
  simp only [List.all_cons,List.all_nil,released,used,Bool.true_and]

private theorem guard (r : Route) :
    SharedCheck.guard people.verification people.sha (inputs history) (batch (invoke r)) = true := by
  have yes (q : Route) : SharedCheck.safe people.verification people.sha 0 (accepted r).val
      (.invoke (invoke q)) = true := rfl
  have tag : (batch (invoke r)).tag = some (0,(accepted r).val) := by simp [batch,tagged]
  exact test tag (allInputs _ (safe r) yes)

private theorem fresh {α : Type} (f : PostedHistory.Batch 3 → α)
    (inj : ∀ r q, f (batch (invoke r)) = f (batch (invoke q)) → r = q) :
    ((posted opening history).map f).Nodup := by
  rw [projected]
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,
    not_false_eq_true,List.nodup_nil,not_or,or_false,and_true]
  exact ⟨⟨fun e => Route.noConfusion (inj _ _ e),fun e => Route.noConfusion (inj _ _ e)⟩,
    fun e => Route.noConfusion (inj _ _ e)⟩

theorem checked :
    SharedSafety.accept policy.users opening history (WriterAudit.permits policy) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,ok⟩
  have first : ((posted opening history).map (SharedCheck.request people.verification)).Nodup := by
    apply fresh
    intro r q eq
    simp only [SharedCheck.request,batch,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact sameRoute (congrArg (CanonicalRequest.signed SignedExample.sha) eq.2)
  have second :
      ((posted opening history).map (SharedCheck.message people.verification people.sha)).Nodup := by
    apply fresh
    intro r q eq
    simp only [SharedCheck.message,batch,tagged,Option.map_some,Option.some.injEq,Prod.mk.injEq] at eq
    exact sameRoute eq.2
  rw [SharedCheck.accepted,SharedCheck.check,decide_eq_true first,decide_eq_true second,projected]
  simp only [List.all_cons,List.all_nil,guard,Bool.and_true]

theorem loaded (r : Route) :
    KeyContinuity.Loaded decode false file file key (delivery r) :=
  ⟨frozen.client,frozen.browser,frozen.order,frozen.literal,frozen.present,frozen.selected⟩

theorem read (r : Route) :
    WriterBody.decode policy.users 0 (accepted r).val.body =
      some (WriterBody.input (approval r).ticket) := by
  obtain ⟨req,tag,_,_,body⟩ := WriterBody.recovered (PostedHistory.lookup_iff.mp (selected r))
  rw [tagged] at tag
  obtain ⟨k,same⟩ := Prod.mk.inj (Option.some.inj tag)
  rw [← k,← same] at body
  exact body

private theorem location (r : Route) :
    ∃ l tail t, history = l ++ .invoke (invoke r) :: tail ∧
      Ledger.run (invoke r).inv.auth (ledger opening l) (invoke r).inv.ops = some t ∧
      (invoke r).inv.ops ≠ [] := by
  cases r with
  | deposit =>
    exact ⟨[.observe (.send 0 (.browser (delivery .deposit)))],action .burn ++ action .claim,
      mintedLedger,rfl,rfl,by decide⟩
  | burn =>
    exact ⟨action .deposit ++ [.observe (.send 0 (.browser (delivery .burn)))],action .claim,
      burnedLedger,rfl,rfl,by decide⟩
  | claim =>
    exact ⟨action .deposit ++ action .burn ++ [.observe (.send 0 (.browser (delivery .claim)))],[],
      paidLedger,rfl,rfl,by decide⟩

/-- A release of a matching request must come from that route's own
    send. The other browser sends have distinct nonce fields. -/
theorem only {j : Nat} {msg : Delivery (people.context j)} {r : Route}
    (hit : .send j (.browser msg) ∈ events history)
    (bound : SharedSafety.Released people 0 (accepted r) j msg) :
    j = 0 ∧ msg = delivery r := by
  change SignerTimeline.Event.send j (.browser msg) ∈
    [SignerTimeline.Event.send (p := people) 0 (.browser (delivery .deposit)),
     .send 0 (.browser (delivery .burn)),.send 0 (.browser (delivery .claim))] at hit
  have single (q : Route) (same : SignerTimeline.Event.send (p := people) j (.browser msg) =
      .send 0 (.browser (delivery q))) : j = 0 ∧ msg = delivery r := by
    cases same
    have eq := sameRoute (r := r) (q := q) bound.2.2.2.1
    subst q
    exact ⟨rfl,rfl⟩
  rcases List.mem_cons.mp hit with first | rest
  · exact single .deposit first
  rcases List.mem_cons.mp rest with second | last
  · exact single .burn second
  exact single .claim (List.mem_singleton.mp last)

theorem signing (r : Route) :
    ∃ l tail t, history = l ++ .invoke (invoke r) :: tail ∧
      Ledger.run (invoke r).inv.auth (ledger opening l) (invoke r).inv.ops = some t ∧
      SharedSafety.Secure history l tail t 0 (accepted r) ∧
      SharedSafety.Earliest l 0 (accepted r) 0 (delivery r) ∧
      WriterKey.Signed (p := people) policy.users 0 (accepted r)
        (WriterBody.input (approval r).ticket) 0 (delivery r) := by
  obtain ⟨l,tail,t,split,ran,active⟩ := location r
  obtain ⟨k,req,tag,_,_,secure⟩ := SharedSafety.atCall coherent checked split ran active
  rw [tagged] at tag
  cases tag
  obtain ⟨j,msg,early⟩ := secure.first
  have hit : SignerTimeline.Event.send (p := people) j (.browser msg) ∈ events l := by
    obtain ⟨left,right,eq,_⟩ := early.2
    rw [eq]
    simp
  have all : events l ⊆ events history := by
    rw [split,show events (l ++ .invoke (invoke r) :: tail) = events l ++ events tail by simp [events]]
    exact List.subset_append_left _ _
  obtain ⟨rfl,rfl⟩ := only (all hit) early.1
  exact ⟨l,tail,t,split,ran,secure,early,WriterKey.signedBy (read r) early.1 rfl⟩

theorem exported (r : Route) :
    PrivateRecord.chars (KeyContinuity.written (stage key)) = some (key ++ "\n") ∧
    ClientEcho.Projection.signerKey key = (delivery r).input.secret ∧
    SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
      some (people.secret 0) ∧
    WriterKey.Signed (p := people) policy.users 0 (accepted r)
      (WriterBody.input (approval r).ticket) 0 (delivery r) := by
  obtain ⟨_,_,_,_,_,_,_,signed⟩ := signing r
  obtain ⟨_,selected,parsed⟩ := KeyContinuity.selected (loaded r) rfl
  exact ⟨PrivateRecord.chars_iff.mpr (KeyContinuity.emitted emittedKey).1,selected,parsed,signed⟩

end SoraSwap.N3xKeyExamples
