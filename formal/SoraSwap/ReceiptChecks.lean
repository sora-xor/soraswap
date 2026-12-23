/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReceiptSource
import SoraSwap.ExportChecks

/-! Synthetic records exercise complete delivery selection. The verifier
answers are test inputs. No block proofs, private keys or live signatures
are needed to check the denial of repeated payloads. -/
namespace SoraSwap.ReceiptChecks
open ReceiptSelection (Verifier Block Committed verify authenticate)
open EmissionInput (Delivery row capture)
open EmissionExample (input)
open ExportSample (sample cut word)
open ExportRecord (Record write)
open ExportGate (Policy receive)

set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

def block : Block := ⟨cut,2,2⟩
def approved : Verifier := ⟨fun _ _ => true,fun _ => true⟩
def first : Delivery := ⟨[10,11],[12]⟩
def second : Delivery := ⟨[13],[14,15]⟩
def left : Committed := ⟨some first,some 0,0,(word 11).val⟩
def right : Committed := ⟨some second,some 1,1,(word 13).val⟩

theorem selected :
    authenticate approved block input.pin [left,right] input.deliveries = some [0,1] := by
  decide +kernel

def batch : ReceiptSource.Batch := ⟨block,[left,right]⟩

theorem selectedCalls :
    ReceiptSource.check approved batch input = true ∧
    ReceiptSource.check approved batch {input with checked := input.checked.reverse} = false ∧
    ReceiptSource.check approved batch {input with parent := word 8} = false ∧
    ReceiptSource.check approved batch {input with result := word 8} = false ∧
    ReceiptSource.check approved ⟨block,[left,{right with identity := left.identity}]⟩
      {input with checked := [⟨EmissionExample.first,[]⟩,⟨EmissionExample.first,[]⟩]} = false := by
  decide +kernel

theorem matched :
    ∃ d r, ReceiptSource.Match approved batch input 1 input.checked[1] d r ∧
      d = second ∧ r = right := by
  have s := ReceiptSource.exact.mp selectedCalls.1
  obtain ⟨d,r,h⟩ := ReceiptSource.atCall s
    (List.getElem?_eq_getElem (show 1 < input.checked.length by decide +kernel))
  exact ⟨d,r,h,Option.some.inj h.delivery.symm,Option.some.inj h.record.symm⟩

theorem empty :
    authenticate approved ⟨cut,0,0⟩ input.pin [] [] = some [] ∧
    authenticate approved block input.pin [] [] = none := by
  decide +kernel

theorem gaps :
    ReceiptOrder.ordered (verify approved block) [left,{right with network := some 2}]
      input.deliveries = some [0,2] ∧
    authenticate approved block input.pin [left,{right with network := some 2}]
      input.deliveries = none ∧
    authenticate approved block input.pin [left,{right with output := 2}]
      input.deliveries = none := by
  decide +kernel

theorem extraOutputs :
    authenticate approved {block with outputs := 3} input.pin [left,right] input.deliveries = none ∧
    authenticate approved ⟨cut,3,3⟩ input.pin [left,right] input.deliveries = none := by
  decide +kernel

theorem nonexternal :
    authenticate approved block input.pin [left,{right with external := none}]
      input.deliveries = none := by
  decide +kernel

theorem badWitness :
    authenticate {approved with witness := fun r => decide (r.identity ≠ right.identity)}
      block input.pin [left,right] input.deliveries = none := by
  decide +kernel

theorem changedBytes :
    authenticate approved block input.pin [left,right] [first,{second with payload := [12]}] = none ∧
    authenticate approved block input.pin [left,right] [first,{second with signature := [14,14]}] = none := by
  decide +kernel

theorem notIncluded :
    authenticate {approved with included := fun _ r => decide (r.identity ≠ left.identity)}
      block input.pin [left,right] input.deliveries = none := by
  decide +kernel

theorem wrongPin :
    authenticate approved block {input.pin with header := word 7}
      [left,right] input.deliveries = none := by
  decide +kernel

theorem unpinned :
    authenticate approved {block with cut := {cut with global := false}}
      input.pin [left,right] input.deliveries = none ∧
    authenticate approved {block with cut := {cut with pin := {cut.pin with height := 1}}}
      {input.pin with height := 1} [left,right] input.deliveries = none := by
  decide +kernel

theorem indexBounds :
    authenticate approved block input.pin [left,{right with network := none}] input.deliveries = none ∧
    ReceiptOrder.ordered (verify approved block) [left,{right with network := some (2^32)}]
      input.deliveries = none ∧
    ReceiptOrder.ordered (verify approved block) [left,{right with network := some (2^32-1)}]
      input.deliveries = some [0,2^32-1] := by
  decide +kernel

/-- Keep the original positions and byte count. The second transaction
now has the first payload under a different detached signature. -/
def copy : Delivery := ⟨first.payload,[14]⟩
def repeated : Record := {sample with transactions := capture [first,copy]}

theorem duplicate :
    first.signature ≠ copy.signature ∧
    verify approved block left first = some 0 ∧
    verify approved block {right with external := some copy} copy = some 1 ∧
    authenticate approved block input.pin [left,{right with external := some copy}]
      [first,copy] = none ∧
    KeyedCoverage.complete repeated.transactions = true ∧
    ReceiptShape.check repeated.transactions = false := by
  decide +kernel

theorem representable : EmissionRecovery.possible (write repeated) := by
  refine ⟨{input with deliveries := [first,copy]},2150,fun _ _ => true,?_⟩
  apply (EmissionWriter.exact (by decide : 2150 < 2^64) (fun _ _ _ => rfl)).mpr
  exact ⟨by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩

theorem denied (p : Policy) (sig : String) : receive p ⟨write repeated,sig⟩ = none := by
  exact ExportGate.repeated (r := repeated) (i := 0) (j := 1)
    (x := row 0 first) (y := row 1 copy) rfl rfl rfl rfl (by decide +kernel)

end SoraSwap.ReceiptChecks
