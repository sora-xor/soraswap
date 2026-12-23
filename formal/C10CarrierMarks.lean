/- SPDX-License-Identifier: Apache-2.0 -/
import C10CarrierRejection

/-! A nonempty mark has an earlier browser send even when the marked
call produces no principal payment and no payment receipt. -/
namespace CarrierMarks
open SoraSwap
open MultiSigner (events invocations ledger)
open SignerTimeline (Population Event)
open WireList (Capture capture)
open WireTrace (browser)
open SigningFiles (Bytes)
open SerialGate (Policy)
open SerialRun (steps)
open CarrierSources (Source payload)
open CarrierCalls (classify)
open CarrierGate (Head Proposal check)
open CarrierSequence (replay)
set_option Elab.async false

variable {n k : Nat} {p : Population} {cfg : Policy} {start last : Head n}
  {job : Proposal p n} {jobs : List (Proposal p n)} {raw : Bytes} {v : Capture}

theorem atIndex (ok : check cfg start job = some (last,raw))
    (pos : job.marks[k]? = some (some v)) :
    ∃ l c r, steps job.pages = l ++ .invoke c :: r ∧ (invocations l).length = k ∧
      (∃ i req d, c.tag = some (i,req) ∧ Event.send i (.browser d) ∈ events l ∧
        req.val = d.sent.req ∧ capture d = v) ∧
      Source.tracked ⟨payload v,classify (ledger start.book.balances l) c⟩ ∈ job.sources := by
  have attempts := (CarrierGate.accepted.mp ok).2.1
  have lt : k < (invocations (steps job.pages)).length := by
    rw [(CarrierAttempts.accepted.mp attempts).1]
    exact (List.getElem?_eq_some_iff.mp pos).choose
  have found := List.getElem?_eq_getElem lt
  unfold invocations at found
  obtain ⟨l,x,r,split,inv,idx⟩ := CarrierSources.splitAt found
  cases x with
  | observe => contradiction
  | invoke c =>
    have hit : job.marks[(invocations l).length]? = some (some v) := by
      rw [show (invocations l).length = k from idx,pos]
    have allowed := (CarrierAttempts.included attempts split hit).2
    obtain ⟨_,_,tag,_⟩ := WireList.item_iff.mp (CarrierAttempts.authenticated.mp allowed).2.1
    change (PostedHistory.batch c).tag = some _ at tag
    obtain ⟨⟨i,req⟩,orig,_⟩ := Option.map_eq_some_iff.mp tag
    have entry : (PostedHistory.batch c).tag = some (i,req.val) := by
      rw [PostedHistory.batch,orig]
      rfl
    obtain ⟨d,prior,request,seen⟩ := (CarrierRejection.signed ok split hit entry).1
    exact ⟨l,c,r,split,idx,⟨i,req,d,orig,prior,request,seen⟩,(CarrierRejection.present ok split hit).1⟩

theorem tracked (ok : check cfg start job = some (last,raw)) (marked : some v ∈ job.marks) :
    v ∈ browser (events (steps job.pages)) ∧
    ∃ result, Source.tracked ⟨payload v,result⟩ ∈ job.sources := by
  obtain ⟨_,pos⟩ := List.mem_iff_getElem?.mp marked
  obtain ⟨l,c,r,split,_,⟨i,_,d,_,prior,_,seen⟩,source⟩ := atIndex ok pos
  refine ⟨List.mem_map.mpr ⟨(i,v),WireTrace.recorded.mpr ⟨d,?_,seen⟩,rfl⟩,⟨_,source⟩⟩
  rw [split,events,List.filterMap_append]
  exact List.mem_append_left _ prior

theorem recorded (ok : replay cfg start jobs = some last) (mem : job ∈ jobs)
    (marked : some v ∈ job.marks) :
    v ∈ browser (events (steps (jobs.flatMap Proposal.pages))) := by
  obtain ⟨l,r,split⟩ := List.append_of_mem mem
  rw [split] at ok ⊢
  obtain ⟨_,_,rest⟩ := CarrierSequence.append.mp ok
  obtain ⟨_,_,one,_⟩ := CarrierSequence.cons.mp rest
  simp only [List.flatMap_cons,List.flatMap_append,steps,events,browser,
    List.filterMap_append,List.map_append,List.mem_append]
  exact .inr (.inl (tracked one marked).1)

theorem retained {later : List (Proposal p n)} (sound : CarrierIndex.Sound start.index)
    (ok : replay cfg start (jobs ++ job :: later) = some last) (marked : some v ∈ job.marks) :
    (∃ result, Source.tracked ⟨payload v,result⟩ ∈ job.sources) ∧
    last.index.lookup (CarrierIdentity.key v) = some (start.index.tip + jobs.length + 1) := by
  obtain ⟨_,_,rest⟩ := CarrierSequence.append.mp ok
  obtain ⟨_,_,one,_⟩ := CarrierSequence.cons.mp rest
  obtain ⟨result,source⟩ := (tracked one marked).2
  exact ⟨⟨result,source⟩,CarrierSequence.recorded sound ok (CarrierSources.bound source)⟩

open Lean in
run_elab do
  for name in #[`CarrierMarks.atIndex,
      `CarrierMarks.tracked,
      `CarrierMarks.recorded,
      `CarrierMarks.retained] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CarrierMarks
