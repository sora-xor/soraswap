/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnTree

/-! Serialization boundaries, occurrence costs and transcript rejection. -/
namespace SoraSwap.CodeC10ReturnChecks
open CodeC10ReturnRecord (schemaSize size limit)
open CodeC10ReturnGas (Grant Valid assess maximum actual refund)
open CodeC10ReturnTree (Trace walk)
open CodeC10DeliverySchema (plan)
open IdSyntax (Profile)

theorem lengths :
    ((plan "dlmm.dlmm_pool.execution_account").map schemaSize = some 59) ∧
    ((plan "dlmm.dlmm_pool.swap_exact_in_base").map schemaSize = some 59) ∧
    ((plan "dlmm.dlmm_router.router_config").map schemaSize = some 117) ∧
    ((plan "launchpad.liquidity_executor.executor_config").map schemaSize = some 137) :=
  by decide +kernel

theorem exactCap :
    size [1048435] = limit ∧ size [1048436] = limit+1 ∧
    (assess 59 maximum [1048435]).isSome ∧ assess 59 maximum [1048436] = none ∧
    assess 59 (maximum+1) [39] = none := by decide +kernel

theorem positions :
    assess 117 1176 [39,39,39,39,39,39] = none ∧
    assess 117 1177 [39,39,39,39,39,39] = some ⟨687,490⟩ := by decide +kernel

theorem refunds :
    let g : Grant := ⟨1000,700,700,100,550⟩
    Valid g ∧ actual g ⟨300,201⟩ = 651 ∧ refund g ⟨300,201⟩ = 49 ∧
    ¬Valid {g with remaining := 601} ∧ ¬Valid {g with reserved := 699} ∧
    ¬Valid {g with limit := 699} := by decide +kernel

theorem missing (p : Profile) (env : CodeC10ChildTree.Env) (j : CodeC10GuestCalls.Invocation) (n : Nat) (v : CodeC10GuestHistory.Occurrence)
    (k : CodeC10GuestCalls.Invocation) (c : CodeC10ArgumentHeap.Cursor) :
    walk p env n j j.ctx.gas 0 [v] [.node k []] [.call c []] [] = none := by cases n <;> rfl

theorem trailing (p : Profile) (env : CodeC10ChildTree.Env) (j : CodeC10GuestCalls.Invocation) (n : Nat) (t : Trace) :
    walk p env n j j.ctx.gas 0 [] [] [] [t] = none := by cases n <;> rfl

end SoraSwap.CodeC10ReturnChecks
