# SPDX-License-Identifier: Apache-2.0
"""Check the same publication against two different synthetic credential stores."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_commit import _image
from test_code_intent_release import IMPORTS, COMMON
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
open CodeIntentAdaptive (Plan Response)
open CodeIntentOutput (Inputs Related publish Protected)
def allKeys : CodeIntentSession.Scope := ⟨fun _ => True,fun _ => True,fun _ => True⟩
def questions : Plan 4 allKeys :=
  .ask solver 4 (.fill 12) trivial fun answer =>
    if answer.2 then .read maker 4 trivial (fun _ => .done) else .done
def one : Response 4 → Chunks
  | .view (some row) => frame ["view",toString (row[1]?.getD 0)]
  | .writer (some row,true) => showRow row
  | _ => frame ["failed"]
def fmt : CodeIntentOutput.Format 4 := ⟨List.flatMap one,frame ["prior"],frame ["later"]⟩
def people2 : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def snapshot : Escrow.State 4 := ⟨{till with balance := fun a i =>
  if a = 10 then if i = 0 then 540 else if i = 1 then 260 else 0 else till.balance a i},
  fun i => if i = 4 then some ⟨⟨0,10,260,15,.intent 11 6 3333 77⟩,12,none⟩ else none⟩
#guard observe snapshot == observe held
def profile (p : SignerTimeline.Population) (privateText : String) : Inputs 4 :=
  ⟨snapshot,CodeIntentIsolation.publicRule (fun _ _ _ _ => true),p,[],[0],[privateText],codecs,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),privateText]⟩⟩
def a := profile people "first-user-data"
def b := profile people2 "second-user-data"
def emit := publish image market cfg questions fmt
"""


class IntentOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentOutput", "SoraSwap.CodeIntentAdaptive", "SoraSwap.PermitFunding")
        cls.subject = "import SoraSwap.CodeIntentOutput\n" + IMPORTS + _image() + COMMON + MODEL

    def test_changed_credentials_same_receipt(self):
        check_bundle(self.subject + """
#guard people.secret 0 != people2.secret 0
#guard emit a == some (frame ["prior","router","3","28","end","view","2","later"])
#guard emit a == emit b
#guard (emit {b with credentials := a.credentials}).isNone
#guard (emit {b with texts := ["unlisted"]}).isNone
#guard (emit (profile people2 "endview")).isNone
#guard (emit (profile people2 "2later")).isNone
#guard (emit (profile people2 "priorrouter")).isNone
""", ROOT / "formal")

    def test_joint_exclusions(self):
        check_bundle(self.subject + """
theorem reflexive (s : Escrow.State 4) :
    CodeIntentSession.Same allKeys s s ∧
    CodeIntentFunds.Balances (fun _ => True) s.ledger s.ledger :=
  ⟨⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩,⟨fun _ => Iff.rfl,fun _ _ _ => rfl⟩⟩
theorem relatedProfiles : Related cfg questions (fun _ => True) (fun _ => True) a b := by
  constructor
  · exact (reflexive snapshot).1
  · trivial
  · exact (reflexive snapshot).2
  · unfold CodeIntentIsolation.Compatible CodeIntentFunds.Agreement
    intros
    rfl
  · trivial
  · trivial
  · simp only [questions,CodeIntentIsolation.uses,CodeIntentFunds.allowed,true_and]
    intro r
    split <;> simp [CodeIntentIsolation.uses]
example {x} (ok : CodeIntentImage.Checked x) {left right}
    (l : publish x.file market cfg questions fmt a = some left)
    (r : publish x.file market cfg questions fmt b = some right) :
    left = right ∧ Protected a left ∧ Protected b left :=
  CodeIntentOutput.joint ok relatedProfiles l r
""", ROOT / "formal")

    def test_binary_key_split_across_whole_session(self):
        check_bundle(self.subject + """
def binary2 := SigningBoundary.der (people2.secret 0)
def chunks : CodeIntentOutput.Format 4 :=
  ⟨fun _ => [(true,(binary2.drop 9).take 21)],
    [(true,binary2.take 9)],[(true,binary2.drop 30)]⟩
#guard (publish image market cfg questions chunks b).isNone
#guard (publish image market cfg questions {fmt with later := [(false,[])]} b).isNone
#guard (publish image market cfg questions {fmt with prior := frame ["clean"]} b).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
