/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchArchive
import SoraSwap.SiteExamples

/-!
Two synthetic requests use the generated seed_bin and fund_reserve
bodies and operand bindings. Both can transfer one base unit from the
same source to the same destination. The table has only these two rules.
The synthetic directory, signatures and opening balances are fixtures.
Successful ledger replay does not authenticate the choice or establish
which projected path the product would take.
-/
namespace SoraSwap.BranchTapeExamples
open BranchTape (pack read replay rows)
open BranchArchive (width report)
open SiteExamples (rule coverRule)
open SiteCandidates (Context)
open AssetPermitExamples (request)
open Ledger (Op)
open LiquidityPostedExamples (unit)
open WriterExample (op)
open RequestBook (Ticket)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 512

def context : Context 3 :=
  {SiteExamples.cover with entries := [rule.entry,coverRule.entry], table := [rule,coverRule]}

def seed : Ticket := (0,request "dlmm.dlmm_pool" "seed_bin"
  (some "{\"position_id\":\"position\",\"bin_id\":\"5\",\"base_amount\":\"1\",\"quote_amount\":\"6\"}"))

def reserve : Ticket := (0,request "cover.policy_manager" "fund_reserve" (some "{\"amount\":\"1\"}"))

def keys := [seed,reserve]
def base : Op 3 := ⟨10,.transfer 0 1 unit⟩

theorem choices :
    rows context keys = [[[base,op],[base],[op]],[[base]]] := by
  decide +kernel

theorem distinct : keys.Nodup := by decide +kernel

theorem count :
    width context keys = 1 ∧ width context [seed] = 1 ∧ width context [reserve] = 0 := by
  have table := choices
  simp only [rows,keys,List.map_cons,List.map_nil,List.cons.injEq] at table
  simp only [width,rows,keys,List.map_cons,List.map_nil,table.1,table.2.1]
  decide +kernel

theorem decoded :
    read context keys [0] = some [[base,op],[base]] ∧
    read context keys [1] = some [[base],[base]] ∧
    read context keys [2] = some [[op],[base]] := by
  simp only [BranchTape.read,distinct,ite_true,choices]
  decide +kernel

theorem encoded :
    pack id context keys [[base,op],[base]] = some [0] ∧
    pack id context keys [[base],[base]] = some [1] ∧
    pack id context keys [[op],[base]] = some [2] := by
  simp only [pack,distinct,ite_true,choices]
  decide +kernel

theorem cut :
    read context [seed] [1] = some [[base]] ∧
    read context [reserve] [] = some [[base]] := by
  have result := BranchArchive.split (front := [seed]) (back := [reserve])
    (first := [[base]]) (last := [[base]]) decoded.2.1 rfl
  rw [count.2.1] at result
  exact result

theorem refused :
    read context keys [] = none ∧ read context keys [0,0] = none ∧
    read context keys [3] = none ∧
    pack id context keys [[op,base],[base]] = none ∧
    pack id context keys [[],[base]] = none := by
  simp only [BranchTape.read,pack,distinct,ite_true,choices]
  decide +kernel

/-- Equal payments are possible at two different calls, while the
    same request cannot be presented twice with two selector ranks. -/
theorem duplicate :
    read context [seed,seed] [1,1] = none ∧
    pack id context [seed,seed] [[base],[base]] = none := by
  simp [BranchTape.read,pack]

def opening : Ledger.State 3 :=
  let available := fun a => if a = 10 then 2 * unit else if a = 11 then 6 * unit else 0
  ⟨fun a => if a = 10 ∨ a = 11 then .closed else .absent,available,
    fun a i => if i = 0 then available a else 0⟩

theorem backed : Ledger.Backed opening := by
  intro a
  by_cases h : a = 10
  · subst a
    decide +kernel
  by_cases g : a = 11
  · subst a
    decide +kernel
  simp [opening,h,g]
  rfl

def balances (code : List Nat) :=
  (replay context opening keys code).map fun r => (r.2.balance 10 0,r.2.balance 11 0)

theorem paid :
    balances [0] = some (0,0) ∧ balances [1] = some (0,6*unit) ∧
    balances [2] = some (unit,0) ∧ balances [3] = none := by
  simp only [balances,replay,decoded.1,decoded.2.1,decoded.2.2,refused.2.2.1]
  decide +kernel

theorem wallet :
    report context 0 10 (2*unit) keys [1] = some ⟨⟨2*unit,0⟩,0⟩ ∧
    report context 0 10 (2*unit) keys [2] = some ⟨⟨unit,0⟩,unit⟩ ∧
    report context 0 10 (2*unit) keys [3] = none := by
  simp only [report,decoded.2.1,decoded.2.2,refused.2.2.1]
  exact ⟨rfl,rfl,rfl⟩

end SoraSwap.BranchTapeExamples
