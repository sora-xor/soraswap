# SPDX-License-Identifier: Apache-2.0
"""Exercise the DLMM disclosure gate on synthetic reads and point openings."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle


class DlmmDisclosure(unittest.TestCase):
    def test_joined_output(self):
        build_lean_modules("SoraSwap.CodeC10DlmmPackets")
        check_bundle("""
import SoraSwap.CodeC10DlmmPackets
open SoraSwap
open CodeC10DlmmDisclosure (check)
open CodeC10DlmmSequence (Bundle)
open CodeC10DlmmWitness (Evidence)
open CodeC10GuestDisclosure (Reads)
open SigningFiles (Bytes)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def emptyKeys : ClientEcho.Credentials := ⟨none,none,[]⟩
def login : ClientEcho.Credentials := ⟨none,some ("user","ABC"),[]⟩
def tag : StateRoot.Word := ⟨List.replicate 32 0,by simp⟩
def enrolled : ClientEcho.Credentials := ⟨none,none,[SigningKeys.encode .secret true tag]⟩
def users : SignerTimeline.Population :=
  ⟨id,fun _ => tag,fun _ => tag,fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def log : List (SignerTimeline.Event users) := []
def before : Reads := [(true,[65])]
def after : Reads := [(true,[67])]
def table (x : BitVec 8) : Option CodeC10Region.Store := some ⟨⟨8,9⟩,fun _ => x⟩

-- These fixtures exercise the output filter only. No authentication of
-- these synthetic proofs or execution of a guest program is assumed.
def absent (xs : Bytes) : StatePoint.Proof := ⟨1,xs,.vacant,0,[]⟩
def found (xs : Bytes) : StatePoint.Proof := ⟨1,[70],.found xs,1,[]⟩
def market : Bundle := ⟨[absent [65,66]],[],[],[]⟩
def holders : Bundle := ⟨[],[],[],[found [66,67]]⟩
def position : Evidence := (tag,some ⟨absent [70],found [65,66,67]⟩)

-- A different guest byte preserves all boundaries and is released.
example : check [market,holders] [position] codecs login log [] ["ABC"]
    before after (table 68) = some [65,68,67] := by decide +kernel

-- A path crosses the left boundary, a value crosses the right, and
-- the position value spans all three pieces.
example : check [market] [] codecs emptyKeys log [] [] before after (table 66) = none ∧
    check [holders] [] codecs emptyKeys log [] [] before after (table 66) = none ∧
    check [] [position] codecs emptyKeys log [] [] before after (table 66) = none := by
  decide +kernel

example : check [] [] codecs login log [] [] before [] (table 66) = some [65,66] ∧
    check [] [] codecs login log [] [] [] after (table 66) = some [66,67] ∧
    check [] [] codecs login log [] [] before after (table 66) = none := by
  decide +kernel

-- A second slash starts a Unicode escape for A. Checking only the
-- prefixes from offset zero misses this decoding.
example : CodeC10ArgumentOutput.clear [[65]] [92,92,117,48,48,52,49] = true ∧
    check [⟨[],[absent [65]],[],[]⟩] [] codecs emptyKeys log [] []
      [(true,[92,92,117])] [(true,[48,52,49])] (table 48) = none := by
  decide +kernel

example : check [] [] codecs emptyKeys log [3] [] before after (table 68) = none ∧
    check [] [] codecs emptyKeys log [] [] [(false,[])] after (table 68) = none ∧
    check [] [] codecs emptyKeys log [] [] before [(false,[67])] (table 68) = none ∧
    check [] [] codecs emptyKeys log [] [] before after none = none := by
  decide +kernel

example : check [] [] codecs enrolled log [3] [] before after (table 68) = some [65,68,67] ∧
    check [] [] codecs enrolled (p := users) [.exposeKey 3] [3] [] before after (table 68) = none ∧
    check [] [] codecs enrolled (p := users) [.exposePassword 1] [] [] before after (table 68) = none := by
  decide +kernel

-- Synthetic pool pointer, quantity and router receipt. Only the
-- concatenation of the last two regions contains the protected text.
example : check [] [] codecs login log [] [] [] [(true,[65]),(true,[66,67])] (table 68) = none ∧
    check [] [] codecs login log [] [] [] [(true,[65]),(true,[69,67])] (table 68) =
      some [68,65,69,67] := by
  decide +kernel

-- These short records isolate the scan. The posting fixture verifies
-- capture from complete encoded envelopes in guest memory.
open CodeC10DlmmPackets (screen Packet)
def first : Packet := ⟨[65],[66],[67],[]⟩
def second : Packet := ⟨[],[66],[],[]⟩
def tailA : Packet := ⟨[],[],[],[65]⟩
def headBC : Packet := ⟨[66],[67],[],[]⟩

-- The return alone passes. A password spanning fields or two
-- different transfers must still cause rejection.
example : check [] [] codecs login log [] [] [] [] (table 68) = some [68] ∧
    screen [] [] codecs login log [] [] [] [first] [68] = false ∧
    screen [] [] codecs login log [] [] [] [tailA,headBC] [68] = false ∧
    screen [] [] codecs login log [] [] [] [headBC,tailA] [68] = true := by
  decide +kernel

-- Join the end of a previous read, a payment and the return itself.
example : screen [] [] codecs login log [] ["ABC"] [65] [second] [65,67] = false ∧
    screen [] [] codecs emptyKeys log [] ["ABC"] [65] [second] [65,68] = false ∧
    screen [] [] codecs login log [] ["ABC"] [65] [second] [65,68] = true ∧
    screen [market] [] codecs emptyKeys log [] [] [65] [second] [65,67] = false ∧
    screen [] [position] codecs emptyKeys log [] [] [65] [second] [65,67] = false ∧
    screen [] [] codecs emptyKeys log [3] [] [65] [second] [65,68] = false ∧
    screen [] [] codecs enrolled log [3] [] [65] [second] [65,68] = true := by
  decide +kernel

example (p : SignerTimeline.Population) (i : Nat) (event : BrowserSubmission.Event (p.context i)) :
    check [] [] codecs emptyKeys [SignerTimeline.Event.send i event] [] []
      before after (table 68) = none := by
  exact CodeC10DlmmDisclosure.missing (i := i) (.inl (.inl ⟨event,by simp⟩)) rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
