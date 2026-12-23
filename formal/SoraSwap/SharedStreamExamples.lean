/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedStream
import SoraSwap.SharedCheckExamples

/-!
The first examples summarize committed calls from the synthetic funding
history. Small request fixtures then separate the two replay checks and
the two kinds of release retained by the preflight.
-/
namespace SoraSwap.SharedStreamExamples

open SharedStream (summary actual check merge combine empty)
open SharedCheckExamples (opening settled retry second disclosed unexpected noPayments
  req msg keys changing lengthOnly post small)
open PermitFunding (people payment)
open SignedExample (pk)
open SignedFunding (root)

theorem slots :
    actual opening noPayments = empty ∧
    (actual opening retry).payments = [some ⟨pk,req.val,msg⟩] ∧
    (actual opening retry).observations = [.release pk msg (some req.val)] ∧
    (actual settled unexpected).observations = [.release pk msg none] ∧
    (actual settled disclosed).observations = [.exposure pk] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem replay :
    check (actual opening retry) = true ∧ check (actual settled second) = true ∧
    check (merge (actual opening retry) (actual settled second)) = false ∧
    check (combine [actual settled second,empty,actual opening retry]) = false := by
  have bad : check (merge (actual opening retry) (actual settled second)) = false := by
    rw [settled,← SharedStream.actual_append,SharedStream.correct]
    exact SharedCheckExamples.cross_window.2.2.2
  refine ⟨?_,?_,bad,?_⟩
  · rw [SharedStream.correct]; exact SharedCheckExamples.accepted_retry
  · rw [SharedStream.correct]; exact SharedCheckExamples.accepted_second
  · rw [SharedStream.combine_right]
    simp only [List.foldr_cons,List.foldr_nil,SharedStream.merge_empty,SharedStream.empty_merge]
    exact (SharedStream.check_comm ..).trans bad

theorem conflicts :
    check (actual settled disclosed) = true ∧ check (actual settled unexpected) = true ∧
    check (merge (actual opening retry) (actual settled disclosed)) = false ∧
    check (merge (actual settled disclosed) (actual opening retry)) = false ∧
    check (merge (actual opening retry) (actual settled unexpected)) = false ∧
    check (merge (actual settled unexpected) (actual opening retry)) = false := by
  obtain ⟨_,_,leak,other⟩ := SharedCheckExamples.browser_only
  rw [← SharedStream.correct,SharedStream.actual_append] at leak other
  exact ⟨rfl,rfl,leak,(SharedStream.check_comm ..).trans leak,other,
    (SharedStream.check_comm ..).trans other⟩

theorem distinction :
    let browser := summary (n := 2) keys lengthOnly [.release 0 (small 7).val true] []
    let alias := summary (n := 2) keys lengthOnly [.release 1 (small 7).val true] []
    let clash := summary (n := 2) keys lengthOnly [.release 1 (small 8).val true] []
    let externalRoute := summary (n := 2) keys lengthOnly [.release 1 (small 7).val false] []
    let leak := summary (n := 2) keys lengthOnly [.exposure 0,.exposure 1] []
    let other := summary (n := 2) keys lengthOnly [.exposure 2,.release 2 (small 7).val false] []
    let paid := summary keys lengthOnly [] [post 0 7]
    (merge browser alias).observations.length = 1 ∧
    (merge browser clash).observations.length = 2 ∧
    (merge browser externalRoute).observations.length = 2 ∧
    leak.observations = [.exposure pk] ∧
    check (merge paid alias) = true ∧ check (merge paid clash) = false ∧
    check (merge paid externalRoute) = false ∧ check (merge leak paid) = false ∧
    check (merge other paid) = true ∧ check (merge paid (merge other alias)) = true := by
  decide +kernel

theorem freshness :
    let paid := summary keys lengthOnly [] [post 0 7]
    let secondAlias := summary keys lengthOnly [] [post 1 8]
    let unrelated := summary keys lengthOnly [] [post 2 7]
    let sameRequest := merge (summary keys changing [] [post 0 7])
      (summary keys changing [] [post 1 7])
    let missing := summary (n := 2) keys lengthOnly [] [⟨root,none,[payment]⟩]
    check (merge paid secondAlias) = false ∧ check sameRequest = false ∧
    check (merge paid unrelated) = true ∧ check missing = false ∧
    check (merge paid missing) = false ∧ (merge paid paid).payments.length = 2 := by
  decide +kernel

/-- The toy hash gives the two bodies the same signed bytes. Only a
    browser release retains the exact request disambiguating them. -/
theorem redaction :
    summary (n := 2) keys lengthOnly [.release 0 (small 7).val false] [] =
      summary (n := 2) keys lengthOnly [.release 1 (small 8).val false] [] ∧
    summary (n := 2) keys lengthOnly [.release 0 (small 7).val true] [] ≠
      summary (n := 2) keys lengthOnly [.release 1 (small 8).val true] [] := by
  refine ⟨rfl,fun h => ?_⟩
  have distinct :
      (summary (n := 2) keys lengthOnly [.release 0 (small 7).val true] []).observations ≠
        (summary (n := 2) keys lengthOnly [.release 1 (small 8).val true] []).observations := by
    decide +kernel
  exact distinct (congrArg SharedStream.Summary.observations h)

/-- Empty intervals may occur anywhere. The right interval's ledger
    still starts after the first transfer, even if its summary arrives first. -/
theorem arrival :
    check (combine [actual settled second,actual opening retry,empty]) = false := by
  have perm : [actual settled second,actual opening retry,empty].Perm
      (SharedStream.intervals opening [retry,second,[]]) :=
    List.Perm.swap _ _ _
  rw [SharedStream.incremental_correct opening _ perm]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  exact SharedCheckExamples.cross_window.2.2.2

end SoraSwap.SharedStreamExamples
