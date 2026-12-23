/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteStatement
import SoraSwap.SiteExamples

/-! Synthetic pool deposit with a zero base amount and six quote units. -/
namespace SoraSwap.SiteReplayExamples
open SiteExamples (key context base alternatives)
open LiquidityPostedExamples (unit opening funded)
open WriterExample (op)
open SiteReplay (scan histories recover applyBatch)
open SiteStatement (report)

set_option exponentiation.threshold 512

def short : Ledger.State 3 :=
  { opening with balance := fun a i =>
      if a = 11 ∧ i = 0 then 6 * unit - 1 else
      if a = 11 ∧ i = 1 then 4 * unit + 1 else opening.balance a i }

private theorem expand (s : Ledger.State 3) :
    histories context s [key] =
      (if (applyBatch s [op]).isSome then [[[op]]] else []) := by
  have all : SiteCandidates.candidates context key.1 key.2 = [[base,op],[base],[op],[]] :=
    alternatives
  have first : applyBatch s [base,op] = none := by
    simp [applyBatch,Ledger.run,Ledger.step,Ledger.allowed,base]
  have second : applyBatch s [base] = none := by
    simp [applyBatch,Ledger.run,Ledger.step,Ledger.allowed,base]
  rw [histories,ite_eq_left (by simp),scan,all]
  simp only [List.flatMap_cons,List.flatMap_nil,List.isEmpty_cons,List.isEmpty_nil,
    Bool.false_eq_true,ite_false,ite_true,first,second,List.nil_append,List.append_nil]
  cases applyBatch s [op] <;> rfl

theorem deposit :
    SiteAgreement.reconstruct context key.1 key.2 [.transfer] = none ∧
    histories context opening [key] = [[[op]]] ∧
    recover context opening [key] = some [[op]] ∧
    applyBatch opening [op] = some funded.ledger := by
  refine ⟨SiteExamples.noGuess.2.1,?_,?_,SiteExamples.paid.2⟩
  · rw [expand]; rfl
  rw [recover,expand]; rfl

theorem receipts :
    report context opening [key] 0 11 = some ⟨⟨6 * unit,0⟩,0⟩ ∧
    report context opening [key] 1 11 = some ⟨⟨0,6 * unit⟩,10 * unit⟩ ∧
    report context opening [key] 2 11 = some ⟨⟨0,0⟩,0⟩ := by
  simp only [report,SiteStatement.unanimous,deposit.2.1]
  decide +kernel

theorem insufficient :
    histories context short [key] = [] ∧ recover context short [key] = none ∧
    report context short [key] 0 11 = none := by
  simp only [recover,report,SiteStatement.unanimous,expand]
  exact ⟨rfl,rfl,rfl⟩

theorem repeated (s : Ledger.State 3) :
    histories context s [key,key] = [] ∧ recover context s [key,key] = none ∧
      report context s [key,key] 0 11 = none := by
  simp [report,SiteStatement.unanimous,recover,histories,SiteAgreement.single]

theorem idle :
    recover context opening [] = some [] ∧
    report context opening [] 0 11 = some ⟨⟨0,0⟩,6 * unit⟩ := by
  exact ⟨rfl,rfl⟩

end SoraSwap.SiteReplayExamples
