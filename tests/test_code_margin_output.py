# SPDX-License-Identifier: Apache-2.0
"""Exercise adaptive receipts with two synthetic signers and complete output streams."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_margin_commit import program
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
COMMON = r"""
open CodeMarginRelease (Chunks)
open CodeMarginAdaptive (Response Policy Plan collect bit)
open CodeMarginFunds (Balances Compatible uses)
open CodeMarginScope (Scope Same Pair)
def scope : Scope 3 := fun i => i = 0
def payer : Fin 4 → Prop := fun i => i = 1
def allow : Policy 4 3 := fun _ _ _ _ => true
def block : Policy 4 3 := fun _ _ _ _ => false
def availableFunds (other : Nat) : Ledger.State 4 :=
  ⟨fun a => if a = 10 then .closed else .absent,fun a => if a = 10 then 1000 + other else 0,
   fun a i => if a ≠ 10 then 0 else if i = 1 then 1000 else if i = 2 then other else 0⟩
def book (owner : Fin 4) (other : Nat) : State 4 3 :=
  ⟨availableFunds other,500*S,fun i =>
    if i = 0 then some ⟨0,500,0,0,10000*S,0⟩
    else some ⟨owner,200,400,400,5000*S,0⟩⟩
def pre := book 3 400
def hidden := book 2 900
theorem shared : Same scope pre hidden := by
  refine ⟨rfl,?_⟩
  intro i
  by_cases eq : i = 0 <;> simp [Pair,pre,hidden,book,eq,scope]
theorem cash : Balances cfg.asset payer pre.ledger hidden.ledger := by
  refine ⟨Iff.rfl,?_⟩
  intro i h
  change i = 1 at h
  subst i
  rfl
theorem compatible : Compatible cfg payer scope allow allow := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rfl
def seize := act 3 1 .liquidate
def script : Plan 4 scope :=
  .read 3 (.health 1) fun info =>
    if info.isSome then .write seize trivial fun hit =>
      if hit.2 then .write (withdraw 100) rfl fun _ =>
        .read 2 (.health 0) fun _ => .done
      else .done
    else .done
def replies (s : State 4 3) (policy : Policy 4 3) :=
  collect file flags cfg policy s script
open CodeMarginOutput (Inputs Protected Related publish)
open PermitFunding (people)
open ClientEcho (utf8)
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def render : Response 4 → Chunks
  | .view (some row) => frame ["view",toString (row[1]?.getD 0)]
  | .writer (some row,true) => frame ["sent",toString row.publications.length]
  | _ => frame ["failed"]
def fmt : CodeMarginOutput.Format 4 := ⟨List.flatMap render,frame ["prior"],frame ["later"]⟩
def second : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def profile (s : State 4 3) (p : SignerTimeline.Population) (text : String) : Inputs 4 3 :=
  ⟨s,allow,p,[],[0],[text],⟨id,id,id⟩,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),text]⟩⟩
def one := profile pre people "margin-one"
def two := profile hidden second "margin-two"
def emit := publish file flags cfg script fmt
"""


class MarginOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginOutput", "SoraSwap.PermitFunding")
        cls.subject = (
            "import SoraSwap.CodeMarginOutput\nimport SoraSwap.PermitFunding\n" + program() + COMMON
        )

    def test_adaptive_disclosure_and_debit_policy(self):
        check_bundle(self.subject + """
example {x} (ok : CodeMarginImage.Checked x) (u v : Policy 4 3) :
    collect x.file flags cfg u pre script = collect x.file flags cfg v hidden script ↔
      (collect x.file flags cfg u pre script).filterMap bit =
      (collect x.file flags cfg v hidden script).filterMap bit :=
  CodeMarginAdaptive.disclosure ok u v shared script
#guard (replies pre allow).filterMap bit == [true,true]
#guard (replies hidden allow).filterMap bit == [true,true]
#guard (replies hidden block).filterMap bit == [false]
#guard currency pre != currency hidden
#guard ((pre.account 1).map (·.owner)) != ((hidden.account 1).map (·.owner))
#guard (replies pre allow).flatMap render == (replies hidden allow).flatMap render
#guard (replies pre allow).flatMap render != (replies hidden block).flatMap render
""", ROOT / "formal")

    def test_distinct_profiles_joint_exclusion(self):
        check_bundle(self.subject + """
theorem debits : uses payer script := by
  simp only [script,uses]
  intro info
  split
  · refine ⟨trivial,?_⟩
    intro reply
    dsimp only
    split
    · exact ⟨trivial,fun _ _ => trivial⟩
    · trivial
  · trivial

example {x} (ok : CodeMarginImage.Checked x) {a b : Chunks}
    (l : publish x.file flags cfg script fmt one = some a)
    (r : publish x.file flags cfg script fmt two = some b) :
    a = b ∧ Protected one a ∧ Protected two a :=
  CodeMarginOutput.joint (payer := payer) (cfg := cfg) (plan := script) (u := one) (v := two) ok ⟨shared,rfl,cash,compatible,debits⟩ l r
#guard people.secret 0 != second.secret 0
#guard emit one == some (frame ["prior","view","200","sent","6","sent","7","view","400","later"])
#guard emit one == emit two
#guard (emit {two with credentials := one.credentials}).isNone
#guard (emit {two with texts := ["unlisted"]}).isNone
#guard (emit {two with events := [.exposeKey 0]}).isNone
""", ROOT / "formal")

    def test_tokens_split_across_views_and_escaped_bytes(self):
        check_bundle(self.subject + r"""
#guard ["priorview","200sent","7view","400later"].all fun text =>
  (emit (profile hidden second text)).isNone
def escaped := frame ["\\u00","41tail"]
def token := "400Atail"
def raw := ((frame ["400"] ++ escaped).map Prod.snd).flatten
example : ¬ List.IsInfix (utf8 token) raw ∧ List.IsInfix (utf8 token) (OutputEscapes.decode raw) :=
  by decide +kernel
def renderEscaped := publish file flags cfg script {fmt with later := escaped}
#guard (renderEscaped two).isSome
#guard (renderEscaped (profile hidden second token)).isNone
""", ROOT / "formal")

    def test_binary_and_encoded_credentials_across_stream(self):
        check_bundle(self.subject + """
def binary := SigningBoundary.der (second.secret 0)
def encoded := utf8 (SigningKeys.encode .secret true (second.secret 0))
def parts (v : SigningFiles.Bytes) : CodeMarginOutput.Format 4 :=
  ⟨fun _ => [(true,(v.drop 9).take 21)],[(true,v.take 9)],[(true,v.drop 30)]⟩
#guard (publish file flags cfg script (parts binary) two).isNone
#guard (publish file flags cfg script (parts encoded) two).isNone
#guard (publish file flags cfg script {fmt with later := [(false,[])]} two).isNone
#guard (publish file flags cfg script {fmt with later := [(true,[])]} two).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
