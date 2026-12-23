/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestDisclosure
import SoraSwap.PermitFunding

/-! Synthetic readbacks only. The watched text is "ab". -/
namespace SoraSwap.CodeC10DisclosureChecks
open CodeC10GuestDisclosure (check Reads)
open CodeC10WordMemory (store)
open ClientEcho (utf8)
open PermitFunding (people)

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def screen (l r : Reads) (v : CodeC10BytePC.Word) :=
  check (p := people) ⟨id,id,id⟩ ⟨none,none,["ab"]⟩ [] [] ["ab"] l r
    (some (store 0x100000 v))

example : screen [(true,[97])] [(true,[33])] 99 =
    some [97,99,0,0,0,0,0,0,0,33] := by decide +kernel

example : screen [(true,[97])] [] 98 = none := by decide +kernel

-- The last digit completes a Unicode escape in the preceding read.
example : screen [(true,utf8 "a\\u006")] [] 50 = none := by decide +kernel

example : screen [] [(true,[98])] 0x6100000000000000 = none := by decide +kernel

example : screen [] [(false,[])] 99 = none := by decide +kernel

example : check (p := people) ⟨id,id,id⟩ ⟨none,none,[]⟩ [] [0] [] [] []
    (some (store 0x100000 99)) = none := by decide +kernel

end SoraSwap.CodeC10DisclosureChecks
