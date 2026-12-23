/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubReturn
import SoraSwap.StatePrincipals

/-! The first return word points to a quantity. A different type,
missing bytes, an incorrectly sized table or a private region fails
even if the reported settlement amount matches the expected result. -/
namespace SoraSwap.CodeC10HubReturnChecks
open StatePrincipals (codec)
open CodeC10ReturnAccess (Source)
open CodeC10Region (Store Memory)
open CodeC10ArgumentHeap (copy)
open CodeC10HubReturn (value)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false
set_option exponentiation.threshold 512

def source : Source := ⟨0x120000,0,[],[]⟩
def packet : Store :=
  ⟨⟨0x100000,0x100008⟩,CodeC10ArgumentWords.write (fun _ => 0) 0 [0x110000]⟩
def amount (q : Int) : Memory := copy (fun _ => 0) 0x110000 (NumericFrame.envelope ⟨.quantity,q,0⟩)

theorem paid :
    value codec source packet (amount 36) = some (36*10^28) ∧
    value codec source packet (amount 35) = some (35*10^28) ∧
    value codec source packet (amount 5) = some (5*10^28) := by decide +kernel

theorem marked :
    value codec {source with labels := [⟨0x100007,0x100008⟩]} packet (amount 36) = none ∧
    value codec {source with labels := [⟨0x110001,0x110002⟩]} packet (amount 36) = none ∧
    value codec {source with heap := 0x110002} packet (amount 36) = none := by decide +kernel

theorem invalid :
    value codec source packet (fun _ => 0) = none ∧
    value codec source {packet with range := ⟨0x100000,0x100010⟩} (amount 36) = none ∧
    value codec source packet
      (copy (fun _ => 0) 0x110000 (NumericFrame.envelope ⟨.integer,36,0⟩)) = none :=
  by decide +kernel

end SoraSwap.CodeC10HubReturnChecks
