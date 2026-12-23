# SPDX-License-Identifier: Apache-2.0
"""Exercise adaptive receipts with two synthetic signers and complete output streams."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_referral_privacy import _subject
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
COMMON = r"""
open CodeReferralRelease (Chunks)
open CodeReferralOutput (Inputs Protected Related publish)
open PermitFunding (people)
open ClientEcho (utf8)
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def render : Response 4 3 → Chunks
  | .view (some row) => frame ["pending",toString (row[4]?.getD 0)]
  | .writer (some row,true) => frame ["sent",toString row.publications.length]
  | _ => frame ["failed"]
def fmt : CodeReferralOutput.Format 4 3 := ⟨List.flatMap render,frame ["prior"],frame ["later"]⟩
def second : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def profile (s : Registry 4 3) (p : SignerTimeline.Population) (text : String) : Inputs 4 3 :=
  ⟨s,allow,p,[],[0],[text],⟨id,id,id⟩,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),text]⟩⟩
def one := profile pre people "member-one"
def two := profile hidden second "member-two"
def emit := publish file digits cfg script fmt
"""


class ReferralOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralOutput", "SoraSwap.PermitFunding")
        cls.subject = _subject() + COMMON

    def test_distinct_profiles_joint_exclusion(self):
        check_bundle(self.subject + """
example {x} (ok : CodeReferralImage.Checked x) {a b : Chunks}
    (l : publish x.file digits cfg script fmt one = some a)
    (r : publish x.file digits cfg script fmt two = some b) :
    a = b ∧ Protected one a ∧ Protected two a :=
  CodeReferralOutput.joint (payer := payer) ok ⟨shared,Or.inr rfl,cash,compatible,uses⟩ l r
#guard people.secret 0 != second.secret 0
#guard emit one == some (frame ["prior","pending","300","sent","9","sent","9","pending","400","later"])
#guard emit one == emit two
#guard (emit {two with credentials := one.credentials}).isNone
#guard (emit {two with texts := ["unlisted"]}).isNone
#guard (emit {two with events := [.exposeKey 0]}).isNone
""", ROOT / "formal")

    def test_tokens_split_across_views_and_escaped_bytes(self):
        check_bundle(self.subject + r"""
#guard ["priorpending","300sent","9pending","400later"].all fun text =>
  (emit (profile hidden second text)).isNone
def escaped := frame ["\\u00","41tail"]
def token := "400Atail"
def raw := ((frame ["400"] ++ escaped).map Prod.snd).flatten
example : ¬ List.IsInfix (utf8 token) raw ∧ List.IsInfix (utf8 token) (OutputEscapes.decode raw) :=
  by decide +kernel
def renderEscaped := publish file digits cfg script {fmt with later := escaped}
#guard (renderEscaped two).isSome
#guard (renderEscaped (profile hidden second token)).isNone
""", ROOT / "formal")

    def test_binary_and_encoded_credentials_across_stream(self):
        check_bundle(self.subject + """
def binary := SigningBoundary.der (second.secret 0)
def encoded := utf8 (SigningKeys.encode .secret true (second.secret 0))
def parts (v : SigningFiles.Bytes) : CodeReferralOutput.Format 4 3 :=
  ⟨fun _ => [(true,(v.drop 9).take 21)],[(true,v.take 9)],[(true,v.drop 30)]⟩
#guard (publish file digits cfg script (parts binary) two).isNone
#guard (publish file digits cfg script (parts encoded) two).isNone
#guard (publish file digits cfg script {fmt with later := [(false,[])]} two).isNone
#guard (publish file digits cfg script {fmt with later := [(true,[])]} two).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
