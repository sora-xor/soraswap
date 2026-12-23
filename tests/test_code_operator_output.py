# SPDX-License-Identifier: Apache-2.0
"""Exercise adaptive receipts with two synthetic signers and complete output streams."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_history import MODEL
from test_code_operator_image import _operator, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
COMMON = r"""
open CodeOperatorRelease (Chunks)
open CodeOperatorAdaptive (Response Policy Plan collect bit)
open CodeOperatorFunds (Payers Balances Compatible uses)
open CodeOperatorSession (Scope Same)
def scope : Scope 3 := fun i => i = 0
def payer : Payers 4 := fun a i => a = 10 ∧ i = 1
def allow : Policy 4 3 := fun _ _ _ _ => true
def block : Policy 4 3 := fun _ _ _ _ => false
def availableFunds (other : Nat) : Ledger.State 4 :=
  ⟨fun a => if a = 10 then .closed else .absent,fun a => if a = 10 then 1000 + other else 0,
   fun a i => if a ≠ 10 then 0 else if i = 1 then 1000 else if i = 2 then other else 0⟩
def book (owner vault : Fin 4) (other : Nat) : State 4 3 :=
  ⟨availableFunds other,none,fun i =>
    if i = 0 then some ⟨⟨0,10,1,10,1,300⟩,⟨300,400,130,300,700,300,true,false⟩,32⟩
    else some ⟨⟨owner,10,vault,10,vault,300⟩,Staking.Operator.initial,0⟩⟩
def pre := book 1 3 400
def hidden := book 2 0 900
def scores : Fin 3 → Nat := fun _ => 10000 * 10^28
theorem shared : Same scope pre hidden := by
  refine ⟨rfl,fun _ h => by simp [scope] at h; subst_vars; rfl,?_,?_⟩
  · intro i h
    by_cases eq : i = 0 <;> simp [pre,hidden,book,eq,CodeOperatorRead.state]
  · intro i d
    by_cases eq : i = 0 <;> simp [pre,hidden,book,eq,CodeOperatorRead.unbond]
theorem cash : Balances payer pre.ledger hidden.ledger := by
  rintro _ _ ⟨rfl,rfl⟩
  exact ⟨Iff.rfl,rfl⟩
theorem compatible : Compatible payer scope allow allow := by
  intro _ _ _ _ _ _ _ _ _ _ _
  rfl
def script : Plan 4 scope :=
  .read (who 3 32 .entry) (.state 1) fun row =>
    if row.isSome then .write claim rfl fun hit =>
      if hit.2 then .write (withdraw 130) rfl fun _ =>
        .read (who 2 131 .entry) (.unbond 0) fun _ => .done
      else .done
    else .done
def replies (s : State 4 3) (policy : Policy 4 3) :=
  collect file assets policy s scores script
open CodeOperatorOutput (Inputs Protected Related publish)
open PermitFunding (people)
open ClientEcho (utf8)
def frame (ss : List String) : Chunks := ss.map fun s => (true,utf8 s)
def render : Response 4 → Chunks
  | .view (some row) => frame ["view",toString (row[1]?.getD 0)]
  | .writer (some row,true) => frame ["sent",toString row.publications.length]
  | _ => frame ["failed"]
def fmt : CodeOperatorOutput.Format 4 3 := ⟨List.flatMap render,frame ["prior"],frame ["later"]⟩
def second : SignerTimeline.Population :=
  {people with secret := fun _ => ⟨List.replicate 32 17,by simp⟩}
def profile (s : State 4 3) (p : SignerTimeline.Population) (text : String) : Inputs 4 3 :=
  ⟨s,allow,p,[],[0],[text],⟨id,id,id⟩,
   ⟨none,none,[SigningKeys.encode .secret true (p.secret 0),text]⟩⟩
def one := profile pre people "operator-one"
def two := profile hidden second "operator-two"
def emit := publish file assets scores script fmt
"""


class OperatorOutputTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorOutput", "SoraSwap.PermitFunding")
        cls.subject = (
            "import SoraSwap.CodeOperatorOutput\nimport SoraSwap.PermitFunding\n" + MODEL + ASSETS
            + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + COMMON
        )

    def test_adaptive_disclosure_and_debit_policy(self):
        check_bundle(self.subject + """
example {x} (ok : CodeOperatorImage.Checked x) (u v : Policy 4 3) :
    collect x.file assets u pre scores script = collect x.file assets v hidden scores script ↔
      (collect x.file assets u pre scores script).filterMap bit =
      (collect x.file assets v hidden scores script).filterMap bit :=
  CodeOperatorAdaptive.disclosure ok u v shared scores script
#guard (replies pre allow).filterMap bit == [true,true]
#guard (replies hidden allow).filterMap bit == [true,true]
#guard (replies hidden block).filterMap bit == [false]
#guard currency pre != currency hidden
#guard ((pre.book 1).map (·.terms.owner)) != ((hidden.book 1).map (·.terms.owner))
#guard (replies pre allow).flatMap render == (replies hidden allow).flatMap render
#guard (replies pre allow).flatMap render != (replies hidden block).flatMap render
""", ROOT / "formal")

    def test_distinct_profiles_joint_exclusion(self):
        check_bundle(self.subject + """
theorem debits {x} (ok : CodeOperatorImage.Checked x) :
    uses x.file assets payer allow pre scores script := by
  simp only [script,uses,CodeOperatorRead.exactView ok,Option.isSome_some,ite_true,
    CodeOperatorPrivacy.observe,CodeOperatorSession.advance,commit,CodeOperatorSession.offer,
    proposal,CodeOperatorRuntime.planned ok,
    CodeOperatorCommit.posted ok (CodeOperatorCommit.compatible complete)]
  constructor
  · intro q eq
    cases eq
    exact ⟨rfl,rfl⟩
  · rw [ite_eq_left (by decide +kernel)]
    simp only [uses,CodeOperatorSession.offer,proposal,CodeOperatorRuntime.planned ok,and_true]
    intro q eq
    cases eq
    exact ⟨rfl,rfl⟩

example {x} (ok : CodeOperatorImage.Checked x) {a b : Chunks}
    (l : publish x.file assets scores script fmt one = some a)
    (r : publish x.file assets scores script fmt two = some b) :
    a = b ∧ Protected one a ∧ Protected two a :=
  CodeOperatorOutput.joint (payer := payer) ok ⟨shared,cash,compatible,debits ok⟩ l r
#guard people.secret 0 != second.secret 0
#guard emit one == some (frame ["prior","view","300","sent","9","sent","9","view","130","later"])
#guard emit one == emit two
#guard (emit {two with credentials := one.credentials}).isNone
#guard (emit {two with texts := ["unlisted"]}).isNone
#guard (emit {two with events := [.exposeKey 0]}).isNone
""", ROOT / "formal")

    def test_tokens_split_across_views_and_escaped_bytes(self):
        check_bundle(self.subject + r"""
#guard ["priorview","300sent","9view","130later"].all fun text =>
  (emit (profile hidden second text)).isNone
def escaped := frame ["\\u00","41tail"]
def token := "130Atail"
def raw := ((frame ["130"] ++ escaped).map Prod.snd).flatten
example : ¬ List.IsInfix (utf8 token) raw ∧ List.IsInfix (utf8 token) (OutputEscapes.decode raw) :=
  by decide +kernel
def renderEscaped := publish file assets scores script {fmt with later := escaped}
#guard (renderEscaped two).isSome
#guard (renderEscaped (profile hidden second token)).isNone
""", ROOT / "formal")

    def test_binary_and_encoded_credentials_across_stream(self):
        check_bundle(self.subject + """
def binary := SigningBoundary.der (second.secret 0)
def encoded := utf8 (SigningKeys.encode .secret true (second.secret 0))
def parts (v : SigningFiles.Bytes) : CodeOperatorOutput.Format 4 3 :=
  ⟨fun _ => [(true,(v.drop 9).take 21)],[(true,v.take 9)],[(true,v.drop 30)]⟩
#guard (publish file assets scores script (parts binary) two).isNone
#guard (publish file assets scores script (parts encoded) two).isNone
#guard (publish file assets scores script {fmt with later := [(false,[])]} two).isNone
#guard (publish file assets scores script {fmt with later := [(true,[])]} two).isSome
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
