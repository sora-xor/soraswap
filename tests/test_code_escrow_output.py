# SPDX-License-Identifier: Apache-2.0
"""Check the same publication against two different synthetic credential stores."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_commit import _image
from test_code_escrow_release import IMPORTS, COMMON
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
open CodeEscrowAdaptive (Plan Response)
open CodeEscrowOutput (Inputs Related publish Protected)
def allKeys : CodeEscrowSession.Scope := ⟨fun _ => True,fun _ => True,fun _ => True⟩
def questions : Plan 4 allKeys :=
  .ask maker 4 offer [] trivial fun answer =>
    if answer.2 then .read taker 4 trivial (fun _ => .done) else .done
def one : Response 4 → Chunks
  | .view (some row) => frame ["view",toString (row[1]?.getD 0)]
  | .writer (some row,true) => showRow row
  | _ => frame ["failed"]
def fmt : CodeEscrowOutput.Format 4 := ⟨List.flatMap one,frame ["prior"],frame ["later"]⟩
def people2 : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def profile (p : SignerTimeline.Population) (privateText : String) : Inputs 4 :=
  ⟨start,CodeEscrowIsolation.publicRule (fun _ _ _ _ => true),p,[],[0],[privateText],codecs,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),privateText]⟩⟩
def a := profile people "first-user-data"
def b := profile people2 "second-user-data"
def emit := publish image cfg questions fmt
"""


class EscrowOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowOutput", "SoraSwap.CodeEscrowEvent", "SoraSwap.PermitFunding")
        cls.subject = "import SoraSwap.CodeEscrowOutput\n" + IMPORTS + _image() + COMMON + MODEL

    def test_changed_credentials_same_receipt(self):
        check_bundle(self.subject + """
#guard people.secret 0 != people2.secret 0
#guard emit a == some (frame ["prior","escrow","1","7","end","view","13","later"])
#guard emit a == emit b
#guard (emit {b with credentials := a.credentials}).isNone
#guard (emit {b with texts := ["unlisted"]}).isNone
#guard (emit (profile people2 "endview")).isNone
#guard (emit (profile people2 "13later")).isNone
#guard (emit (profile people2 "priorescrow")).isNone
""", ROOT / "formal")

    def test_joint_exclusions(self):
        check_bundle(self.subject + """
theorem relatedProfiles : Related cfg questions (fun _ => True) (fun _ => True) a b := by
  constructor
  · exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  · trivial
  · exact ⟨fun _ => Iff.rfl,fun _ _ _ => rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  · trivial
  · trivial
  · simp only [questions,offer,CodeEscrowIsolation.uses,CodeEscrowFunds.allowed,true_and]
    intro r
    split <;> simp [CodeEscrowIsolation.uses]
example {x} (ok : CodeEscrowImage.Checked x) {left right}
    (l : publish x.file cfg questions fmt a = some left)
    (r : publish x.file cfg questions fmt b = some right) :
    left = right ∧ Protected a left ∧ Protected b left :=
  CodeEscrowOutput.joint ok relatedProfiles l r
""", ROOT / "formal")

    def test_binary_key_split_across_whole_session(self):
        check_bundle(self.subject + """
def binary2 := SigningBoundary.der (people2.secret 0)
def chunks : CodeEscrowOutput.Format 4 :=
  ⟨fun _ => [(true,(binary2.drop 9).take 21)],
    [(true,binary2.take 9)],[(true,binary2.drop 30)]⟩
#guard (publish image cfg questions chunks b).isNone
#guard (publish image cfg questions {fmt with later := [(false,[])]} b).isNone
#guard (publish image cfg questions {fmt with prior := frame ["clean"]} b).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
