/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BranchTapeExamples
import SoraSwap.BranchCuts

/-! The same four events fit two assignments to three distinct signed
request bodies under the projected seed_bin rules. These synthetic inputs
demonstrate the reader, without assuming either path was executed. -/
namespace SoraSwap.BranchPartitionExamples
open BranchTapeExamples (context base seed keys)
open BranchPartition (read extract)
open BranchCuts (offsets statement)
open WriterExample (op)
open LiquidityPostedExamples (unit)
open AssetPermitExamples (request)
open RequestBook (Ticket)
open Ledger (Op)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

def second : Ticket := (0,request "dlmm.dlmm_pool" "seed_bin"
  (some "{\"position_id\":\"position\",\"bin_id\":\"6\",\"base_amount\":\"1\",\"quote_amount\":\"6\"}"))

def third : Ticket := (0,request "dlmm.dlmm_pool" "seed_bin"
  (some "{\"position_id\":\"position\",\"bin_id\":\"7\",\"base_amount\":\"1\",\"quote_amount\":\"6\"}"))

def orders := [seed,second,third]
def flat := [base,op,base,op]
def early := [[base,op],[base],[op]]
def late := [[base],[op],[base,op]]

theorem candidates :
    orders.Nodup ∧ BranchTape.rows context orders =
      List.replicate 3 [[base,op],[base],[op]] := by
  decide +kernel

theorem forced :
    read id context keys [base,base] [] = some [[base],[base]] ∧
    read id context keys [base,base] [1] = none ∧
    read id context keys [base] [] = none ∧ read id context keys [base,base,base] [] = none ∧
    read id context keys [base,op] [] = none := by
  simp only [BranchPartition.read,BranchTapeExamples.distinct,ite_true,BranchTapeExamples.choices]
  decide +kernel

theorem repeated :
    read id context [seed,seed] [base,base] [] = none ∧
    BranchBalances.operations id context [seed,seed] [base,base] = none := by
  simp [BranchPartition.read,BranchBalances.operations,BranchBalances.accepted]

theorem ambiguous :
    offsets id context orders flat 0 = [0] ∧ offsets id context orders flat 1 = [1,2] ∧
    offsets id context orders flat 2 = [2,3] ∧ offsets id context orders flat 3 = [4] ∧
    offsets id context orders flat 4 = [] ∧ read id context orders flat [] = none := by
  simp only [offsets,BranchPartition.read,candidates.1,candidates.2,ite_true]
  decide +kernel

theorem ranks :
    extract id context orders flat early = some [0] ∧
    extract id context orders flat late = some [1] ∧
    read id context orders flat [0] = some early ∧ read id context orders flat [1] = some late ∧
    read id context orders flat [2] = none ∧ read id context orders flat [0,0] = none ∧
    extract id context orders flat [[base],[base],[op]] = none := by
  simp only [BranchPartition.read,extract,candidates.1,candidates.2,ite_true]
  decide +kernel

theorem decoded : BranchBalances.operations id context orders flat = some flat := by
  have found := BranchPartition.readable.mp ⟨[0],ranks.2.2.1⟩
  exact BranchBalances.recovered (fun _ _ => Iff.rfl) found

theorem wallet :
    BranchBalances.statement id context orders flat 0 11 (12*unit) = some ⟨⟨12*unit,0⟩,0⟩ ∧
    statement id context orders flat 1 0 10 (2*unit) = some ⟨⟨unit,0⟩,unit⟩ ∧
    statement id context orders flat 1 0 11 (12*unit) = none ∧
    statement id context orders flat 2 1 10 0 = none ∧
    statement id context orders flat 2 1 11 0 = some ⟨⟨0,6*unit⟩,6*unit⟩ := by
  simp only [statement,BranchCuts.consensus,BranchBalances.statement,decoded,ambiguous.2.1,
    ambiguous.2.2.1]
  decide +kernel

end SoraSwap.BranchPartitionExamples
