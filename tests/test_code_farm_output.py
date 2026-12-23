# SPDX-License-Identifier: Apache-2.0
"""Exercise adaptive receipts with two synthetic signers and complete output streams."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_commit import program
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
COMMON = r"""
open CodeFarmOrigins (Chunks)
open CodeFarmAdaptive (Response Policy Plan collect)
open CodeFarmFunds (Same)
open CodeFarmScope (Scope)
def scope : Scope 4 := ⟨fun k => k = "alpha",fun id => id = 0 ∨ id = 1⟩
def allow : Policy 4 := fun _ _ _ _ => true
def block : Policy 4 := fun _ _ _ _ => false
def pre := ready
def hidden : FarmCalls.Snapshot 4 :=
  {pre with
   positions := ("other",3,⟨88,91,0,70,10⟩) :: pre.positions
   funds := fun _ => 100
   payments := []
   ledger := {pre.ledger with
     balance := fun c i => if i = 3 then 123 else pre.ledger.balance c i}}
def script : Plan 4 scope :=
  .read (.mirror "alpha") rfl fun info =>
    if info.isSome then .write ⟨1,1,.stake "alpha" 1⟩ ⟨Or.inr rfl,rfl⟩ fun hit =>
      match hit with
      | .accepted .. => .write ⟨1,1,.unstake "alpha" 1⟩ rfl fun _ =>
          .read (.mirror "alpha") rfl fun _ => .done
      | _ => .done
    else .done
def replies (s : FarmCalls.Snapshot 4) (policy : Policy 4) :=
  collect file host venue policy s script
theorem shared : Same scope venue pre hidden := by
  refine ⟨⟨rfl,rfl,rfl,?_⟩,⟨fun _ _ => Iff.rfl,?_⟩⟩
  · intro k h
    change k = "alpha" at h
    subst k
    rfl
  · intro c _ i h
    change i = 0 ∨ i = 1 at h
    rcases h with rfl | rfl <;> rfl
theorem fitting : CodeFarmClaim.Accurate host venue :=
  ⟨rfl,rfl,rfl,by decide,by decide⟩
open CodeFarmOutput (Inputs Protected Related publish)
open PermitFunding (people)
open ClientEcho (utf8)
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def render : Response 4 → Chunks
  | .view _ (some (.returned (_ :: .quantity stake :: _))) => frame ["view",toString stake]
  | .writer _ (.accepted _ ops) => frame ["sent",toString ops.length]
  | _ => frame ["failed"]
def fmt : CodeFarmOutput.Format 4 := ⟨List.flatMap render,frame ["prior"],frame ["later"]⟩
def second : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def profile (s : FarmCalls.Snapshot 4) (p : SignerTimeline.Population) (text : String) : Inputs 4 :=
  ⟨host,s,allow,p,[],[0],[text],⟨id,id,id⟩,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),text]⟩⟩
def one := profile pre people "farm-one"
def two := profile hidden second "farm-two"
def emit := publish file venue script fmt
"""


class FarmOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmOutput", "SoraSwap.PermitFunding")
        cls.subject = (
            "import SoraSwap.CodeFarmOutput\nimport SoraSwap.PermitFunding\n" + program() + COMMON
        )

    def test_adaptive_disclosure_and_debit_policy(self):
        check_bundle(self.subject + """
#guard (replies pre allow).flatMap render == frame ["view","3","sent","1","sent","1","view","3"]
#guard (replies pre block).flatMap render == frame ["view","3","failed"]
#guard (replies pre allow).flatMap render == (replies hidden allow).flatMap render
""", ROOT / "formal")

    def test_distinct_profiles_joint_exclusion(self):
        check_bundle(self.subject + """
theorem related : Related scope venue one two :=
  ⟨fitting,fitting,shared,CodeFarmAdaptive.constant (fun _ _ => true) scope venue,Or.inl rfl⟩
example {x} (ok : CodeFarmImage.Checked x) {a b : Chunks}
    (l : publish x.file venue script fmt one = some a)
    (r : publish x.file venue script fmt two = some b) :
    a = b ∧ Protected one a ∧ Protected two a :=
  CodeFarmOutput.joint (plan := script) (fmt := fmt) ok ok related l r
#guard people.secret 0 != second.secret 0
#guard emit one == some (frame ["prior","view","3","sent","1","sent","1","view","3","later"])
#guard emit one == emit two
#guard (emit {two with credentials := one.credentials}).isNone
#guard (emit {two with texts := ["unlisted"]}).isNone
#guard (emit {two with events := [.exposeKey 0]}).isNone
""", ROOT / "formal")

    def test_tokens_split_across_views_and_escaped_bytes(self):
        check_bundle(self.subject + r"""
#guard ["priorview","3sent","1view","3later"].all fun text =>
  (emit (profile hidden second text)).isNone
def escaped := frame ["\\u00","41tail"]
def token := "3Atail"
def raw := ((frame ["3"] ++ escaped).map Prod.snd).flatten
example : ¬ List.IsInfix (utf8 token) raw ∧ List.IsInfix (utf8 token) (OutputEscapes.decode raw) :=
  by decide +kernel
def renderEscaped := publish file venue script {fmt with later := escaped}
#guard (renderEscaped two).isSome
#guard (renderEscaped (profile hidden second token)).isNone
""", ROOT / "formal")

    def test_binary_and_encoded_credentials_across_stream(self):
        check_bundle(self.subject + """
def binary := SigningBoundary.der (second.secret 0)
def encoded := utf8 (SigningKeys.encode .secret true (second.secret 0))
def parts (v : SigningFiles.Bytes) : CodeFarmOutput.Format 4 :=
  ⟨fun _ => [(true,(v.drop 9).take 21)],[(true,v.take 9)],[(true,v.drop 30)]⟩
#guard (publish file venue script (parts binary) two).isNone
#guard (publish file venue script (parts encoded) two).isNone
#guard (publish file venue script {fmt with later := [(false,[])]} two).isNone
#guard (publish file venue script {fmt with later := [(true,[])]} two).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
