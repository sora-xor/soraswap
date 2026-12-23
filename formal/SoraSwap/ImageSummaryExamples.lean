/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageSummary
import SoraSwap.ImageInspectionExamples

/-!
Compare the public summary for one synthetic fill across different
browser retries and unrelated deposits. Equal summaries hide the retry
count in this projection. Completeness of the event list is external.
-/
namespace SoraSwap.ImageSummaryExamples
open ImageSummary (Single collapse check reduced summarize)
open ImageReview (Row packet disclose extract)
open ImageInspectionExamples (key sent history unrelated mismatch posted acceptedSend)
open ImageReceiptExamples (env spec world restored)
open WriterArtifactExamples (code delivery snapshot projectFile ticket)
open EscrowAuditExamples (funded)
open SignerTimeline (Event)
open PermitFunding (people)

set_option exponentiation.threshold 512
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

def summary : Single :=
  ⟨key,"alice",some "intents.settlement_router",
    ⟨⟨"testnet","intents.settlement_router",code⟩,code.codeHash,code.codeHash⟩⟩

def report (log : List (Event people)) := collapse (packet env.users log key)

private theorem emit (j : Nat) : extract key (sent j) = some summary.row :=
  ite_eq_left (show people.verification j = people.verification key.1 ∧
    delivery.sent.req = key.2 from ⟨rfl,rfl⟩)

private theorem skip : extract key unrelated = none := by
  have eq := ImageReview.projection (plan := [spec]) (files := [projectFile])
    (x := world) (store := snapshot) (key := key) (log := [unrelated]) ticket
  rw [List.filterMap_cons_none ImageInspectionExamples.excluded,List.filterMap_nil] at eq
  cases hit : extract key unrelated with
  | none => rfl
  | some row =>
    rw [List.filterMap_cons_some hit,List.map_cons] at eq
    contradiction

private theorem address :
    (SourceDirectory.address key.2).bind (env.users key.1).resolve = summary.deployment := by
  have found : SourceDirectory.address key.2 = some ticket.address :=
    (SourceDirectory.recovered restored).2.2
  rw [found]
  rfl

theorem expanded : summary.expand = packet env.users [sent 0] key := by
  rw [packet,address,List.filterMap_cons_some (emit 0),List.filterMap_nil]
  rfl

theorem accepted : check [spec] [projectFile] world snapshot (some summary) = true := by
  rw [check,Option.any_some,expanded,ImageReview.privateCheck]
  exact (acceptedSend 0).1

theorem unchanged {log : List (Event people)} (one : ∃ j, sent j ∈ log)
    (only : ∀ e ∈ log, e = unrelated ∨ ∃ j, e = sent j) :
    report log = some summary := by
  obtain ⟨j,mem⟩ := one
  have hit : summary.row ∈ log.filterMap (extract key) :=
    List.mem_filterMap.mpr ⟨_,mem,emit j⟩
  apply reduced.mpr
  refine ⟨rfl,rfl,address.symm,List.ne_nil_of_mem hit,?_⟩
  intro r member
  obtain ⟨e,seen,read⟩ := List.mem_filterMap.mp member
  rcases only _ seen with rfl | ⟨i,rfl⟩
  · rw [skip] at read; contradiction
  exact Option.some.inj (read.symm.trans (emit i))

theorem once : report [sent 0] = some summary :=
  unchanged ⟨0,List.mem_cons_self⟩ (fun _ hit => .inr ⟨0,List.mem_singleton.mp hit⟩)

theorem postedSummary :
    summarize env.users funded.ledger history = [some summary] := by
  rw [summarize,ImageReview.packets,posted]
  exact congrArg (fun result => [result]) once

theorem retries (j : Nat) (aliases : List Nat) :
    let repeated := report (unrelated :: sent j :: aliases.map sent)
    repeated = report [sent 0] ∧ check [spec] [projectFile] world snapshot repeated = true := by
  have same : report (unrelated :: sent j :: aliases.map sent) = some summary := by
    apply unchanged ⟨j,List.mem_cons_of_mem _ List.mem_cons_self⟩
    intro e hit
    rcases List.mem_cons.mp hit with rfl | rest
    · exact .inl rfl
    rcases List.mem_cons.mp rest with rfl | seen
    · exact .inr ⟨j,rfl⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    exact .inr ⟨i,rfl⟩
  exact ⟨same.trans once.symm,by rw [same]; exact accepted⟩

theorem missing : report [] = none ∧ report [unrelated] = none := by
  simp only [report,packet,List.filterMap_cons_none skip,List.filterMap_nil]
  exact ⟨rfl,rfl⟩

private theorem other : extract key mismatch = some (disclose (EscrowBrowser.delivery .fill)) :=
  ite_eq_left (show people.verification 1 = people.verification key.1 ∧
    (EscrowBrowser.delivery .fill).sent.req = key.2 from ⟨rfl,rfl⟩)

theorem conflict {log : List (Event people)} {j : Nat}
    (one : sent j ∈ log) (another : mismatch ∈ log) : report log = none := by
  cases eq : report log with
  | none => rfl
  | some b =>
    have all := (reduced.mp eq).2.2.2.2
    have first := all _ (List.mem_filterMap.mpr ⟨_,one,emit j⟩)
    have second := all _ (List.mem_filterMap.mpr ⟨_,another,other⟩)
    have different : summary.row.target.code.codeHash ≠
        (disclose (EscrowBrowser.delivery .fill)).target.code.codeHash := by decide +kernel
    exact False.elim (different (congrArg (fun r : Row => r.target.code.codeHash)
      (first.trans second.symm)))

theorem rejected :
    report [sent 0,mismatch] = none ∧
    check [spec] [projectFile] world snapshot (report [sent 0,mismatch]) = false ∧
    check [spec] [projectFile] world snapshot (report [unrelated]) = false := by
  have no : report [sent 0,mismatch] = none :=
    conflict List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [no,missing.2]
  exact ⟨rfl,rfl,rfl⟩

/-- A lone row can be summarized even if it fails local verification. -/
theorem loneMismatch :
    let result := report [mismatch]
    result.isSome = true ∧ check [spec] [projectFile] world snapshot result = false := by
  have supplied : report [mismatch] = some {summary with row := disclose (EscrowBrowser.delivery .fill)} := by
    refine reduced.mpr ⟨rfl,rfl,address.symm,?_⟩
    rw [packet]
    simp only [List.filterMap_cons_some other,List.filterMap_nil,List.forall_mem_singleton,
      ne_eq,not_false_eq_true,List.cons_ne_nil,and_self]
  constructor
  · rw [supplied]; rfl
  · rw [report,ImageSummary.equivalent (fun _ => rfl),ImageReview.privateCheck]
    exact ImageInspectionExamples.rejectsConflict [] []

end SoraSwap.ImageSummaryExamples
