/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ApprovalMeaning
import SoraSwap.OperandEvidence
import SoraSwap.OperationDelta
import SoraSwap.AssetPermitExamples
import SoraSwap.FundingExamples

/-!
Synthetic instruction meanings and ledger transitions. This example uses a
local schema and an always-allow host. It assumes no deployed entrypoint.
-/
namespace SoraSwap.OperationExamples
open AssetInstruction (Decoded Instruction)
open AssetPermitExamples (approve resolve)
open ApprovalMeaning (Program)
open OperationDelta (Change At Blocked)
open FundingExamples (opening allow)
open Ledger (Op State run commit Backed)

def unit := 10^28
def leg : Instruction 3 :=
  .transfer (.param "coin") .authority (.param "recipient") (.param "amount")

def approval := approve "control" "cycle"
  [⟨"coin",.asset⟩,⟨"recipient",.account⟩,⟨"amount",.quantity⟩]
  [("amount","1"),("coin","sale"),("recipient","treasury")]
  [.register (.param "coin"),.mint (.param "coin") .authority (.quoted (2*unit)),
    leg,leg,.burn (.param "coin") (.param "recipient") (.quoted (2*unit))]

def values : AssetValues.Values :=
  [("coin",.asset "sale"),("recipient",.account "treasury"),("amount",.quantity unit)]

def register : Op 3 := ⟨20,.registerOnce⟩
def mint : Op 3 := ⟨20,.mint 0 (2*unit)⟩
def move (dst : Fin 3) (q : Nat) : Op 3 := ⟨20,.transfer 0 dst q⟩
def pay := move 2 unit
def burn : Op 3 := ⟨20,.burn 2 (2*unit)⟩
def ops := [register,mint,pay,pay,burn]

theorem decoded : Decoded approval.input values := by
  unfold Decoded
  decide +kernel

theorem distinct : approval.ticket.signature.keys.Nodup := by decide +kernel

/-- The proposed second transfer matches exactly the stated recipient
    and one whole unit. Changing either field rejects the entire program. -/
theorem approved_iff (dst : Fin 3) (q : Nat) :
    Program resolve "alice" approval.input approval.lines [register,mint,pay,move dst q,burn] ↔
      dst = 2 ∧ q = unit := by
  have issued : approval.lines.mapM (AssetInstruction.issue resolve "alice" values) = some ops :=
    by decide +kernel
  rw [← ApprovalMeaning.exact decoded distinct,issued]
  simp [ops,pay,move,eq_comm]

def helper : AssetBinding.Binding :=
  ⟨[⟨"send",[("who","recipient"),("q","amount"),("token","coin")]⟩],
    ⟨.transfer,[("source","caller"),("destination","who"),
      ("asset_definition","token"),("amount","q")]⟩,approval.ticket.signature.root⟩

theorem provenance :
    OperandEvidence.Provenance resolve approval.ticket values helper pay :=
  OperandEvidence.sourced decoded distinct (AssetOperands.checked (by decide +kernel))

theorem amount :
    OperandEvidence.Evidence resolve approval.ticket values "amount" (.quantity unit)
      2 (.quantity unit) := by
  have path : AssetOperands.Link approval.ticket.signature helper "amount" "amount" :=
    AssetOperands.reference_iff.mp (by decide +kernel)
  obtain ⟨i,x,h,_⟩ := provenance.unique "amount" (.quantity unit) (by decide +kernel) _ path
  have last : approval.ticket.signature.keys[2]? = some "amount" := by decide +kernel
  have index : 2 = i := (List.Nodup.getElem?_inj (by decide) distinct).mp (last.trans h.key.symm)
  rw [index,← h.quantity.1]
  exact h

def start := opening 0
def state (xs : List (Op 3)) := commit allow start xs
def final := state ops

theorem executed : run allow start ops = some final := by rfl

/-- The two identical transfers debit different opening balances. -/
theorem repeated :
    At allow start [register,mint] pay [pay,burn] final
      (state [register,mint]) (state [register,mint,pay]) ∧
    At allow start [register,mint,pay] pay [burn] final
      (state [register,mint,pay]) (state [register,mint,pay,pay]) ∧
    (state [register,mint]).balance 20 0 = 2*unit ∧
    (state [register,mint,pay]).balance 20 0 = unit ∧
    (state [register,mint,pay,pay]).balance 20 0 = 0 ∧
    (state [register,mint,pay,pay]).balance 20 2 = 2*unit := by
  exact ⟨⟨rfl,OperationDelta.step_iff.mpr rfl,rfl⟩,
    ⟨rfl,OperationDelta.step_iff.mpr rfl,rfl⟩,by decide +kernel⟩

theorem different :
    state [register,mint] ≠ state [register,mint,pay] ∧
    state [register,mint,pay] ≠ state [register,mint,pay,pay] := by
  constructor <;> intro eq
  · exact (show (state [register,mint]).balance 20 0 ≠
      (state [register,mint,pay]).balance 20 0 by decide +kernel) (by rw [eq])
  · exact (show (state [register,mint,pay]).balance 20 0 ≠
      (state [register,mint,pay,pay]).balance 20 0 by decide +kernel) (by rw [eq])

theorem cycle :
    Program resolve "alice" approval.input approval.lines ops ∧
    run allow start ops = some final ∧ Backed final ∧
    final.policy 20 = .closed ∧ final.supply 20 = 0 ∧ final.balance 20 2 = 0 := by
  have backed : Backed start := by
    intro a
    simp [start,opening,List.finRange]
  exact ⟨(approved_iff 2 unit).mpr ⟨rfl,rfl⟩,executed,
    (repeated.1.preserves backed).2.2,by decide +kernel⟩

theorem blocked : Blocked allow start ops mint final ∧ Blocked allow start ops pay final := by
  refine ⟨⟨executed,?_⟩,⟨executed,?_⟩⟩
  · intro t h
    have rule := h.policy
    simp [OperationDelta.Transition,mint,cycle.2.2.2.1] at rule
  · intro t h
    have enough : unit ≤ final.balance 20 0 := by simpa [pay,move,Ledger.debit] using (h.balance 0).1
    exact (show ¬ unit ≤ final.balance 20 0 by decide +kernel) enough

theorem rollback (rest : List (Op 3)) :
    run allow start (ops ++ mint :: rest) = none ∧ commit allow start (ops ++ mint :: rest) = start ∧
    run allow start (ops ++ pay :: rest) = none ∧ commit allow start (ops ++ pay :: rest) = start :=
  ⟨blocked.1.failed,blocked.1.rollback,blocked.2.failed,blocked.2.rollback⟩

theorem self (funds : Nat) (t : State 3) :
    Change allow (opening funds) FundingExamples.self t ↔ 3 ≤ funds ∧ t = opening funds := by
  rw [FundingExamples.self,OperationDelta.self_transfer]
  simp [opening,allow]

end SoraSwap.OperationExamples
