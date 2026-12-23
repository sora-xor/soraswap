# SPDX-License-Identifier: Apache-2.0
"""Operator host disclosures, failed admissions and whole-stream filtering."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_operator_commit import ASSETS
from test_code_operator_history import MODEL as HISTORY
from test_code_operator_image import _operator, _table, _words
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = """
import SoraSwap.CodeOperatorPaths
import SoraSwap.CodeOperatorRelease
import SoraSwap.PermitFunding
""" + HISTORY + ASSETS + """
open CodeOperatorPaths (concrete sample)
open CodeOperatorMachine (Path)
open CodeOperatorFootprint (allowed edits)
open CodeOperatorReceipt (report)
open CodeOperatorPrivacy (observe mask projected)
open CodeOperatorSpec (key value)
set_option maxHeartbeats 20000000
"""


def _subject():
    return MODEL + f"def file : CodeImage.File := {_operator(_table(), _words())}\n" + """
def published (p : Path) := (report file (sample p)).map (·.publications)
def details (r : CodeOperatorReceipt.Receipt 4) :=
  (r.trace,r.publications,r.proposal.map fun (flow,amount) =>
    (amount,match flow with
    | .none => (0,0,0,0,0)
    | .deposit a i j q => (1,a,i.val,j.val,q)
    | .release a i j q => (2,a,i.val,j.val,q)))
"""


class OperatorPrivacyTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorPaths", "SoraSwap.CodeOperatorRelease",
                           "SoraSwap.PermitFunding")

    def test_every_host_trace_and_payment_uses_the_masked_row(self):
        check_bundle(_subject() + """
#guard concrete.all fun p =>
  let f := sample p
  let actual := report file f
  actual.isSome && actual.map details == (projected (mask f)).map details &&
    actual.any fun r => r.trace.log.all (allowed p) &&
      CodeOperatorDecode.writes r.trace.log == edits p
#guard !(allowed (.claim .paid) (.publish (value 13)))
#guard !(allowed (.withdraw .paid) (.publish (value 9)))
#guard !(allowed (.bond .active) (.lookup (key 6)))
#guard !(allowed (.heartbeat .active) (.definition (value 13)))
#guard !(allowed (.accrue .paid) (.payment 1364 44 [.authority]))
#guard !(allowed (.request .missing) (.write (key 29) (.encoded 10 .qty)))
#guard !(allowed (.state true) (.publish (value 12)))
#guard published (.accrue .paid) == some
  [.account 0,.account 2,.account 0,.account 2,.asset 20,.quantity 200,.scope 0]
#guard published (.bond .active) == some
  [.account 0,.account 0,.account 0,.account 1,.account 0,.account 1,.asset 10,.quantity 200,.scope 0]
#guard published (.claim .paid) == some
  [.account 0,.account 0,.account 2,.account 0,.account 2,.account 0,.asset 20,.quantity 50,.scope 0]
#guard published (.withdraw .paid) == some
  [.account 0,.account 0,.account 1,.account 0,.account 1,.account 0,.asset 10,.quantity 200,.scope 0]
#guard published (.request .missing) == some [.account 0,.account 0,.asset 10,.table 2]
""", ROOT / "formal")

    def test_failed_owner_check_staged_clear_and_host_admission(self):
        check_bundle(_subject() + """
#guard [Path.claim .wrong,.bond .wrong,.withdraw .wrong,.heartbeat .wrong,.request .wrong].all fun p =>
  published p == some [.account 0,.account 3,.table 2] &&
    (report file (sample p)).any fun r =>
      r.trace.final == .aborted 2 2 && r.proposal.isNone &&
        (CodeOperatorDecode.writes r.trace.log).isEmpty && (CodeOperatorDecode.packets r.trace.log).isEmpty
#guard published (.withdraw .self) == some [.account 0,.account 0,.account 0,.account 0,.table 2]
#guard (report file (sample (.withdraw .self))).any fun r =>
  r.trace.final == .aborted 2 19 && r.proposal.isNone &&
    CodeOperatorDecode.writes r.trace.log == [(key 29,.encoded 10 (.lit 1))] &&
    (CodeOperatorDecode.packets r.trace.log).isEmpty
def ready := (run tick start firstSet).1
def success := observe file assets ready claim
def denied := observe file assets ready (deny claim)
def blocked := observe file assets ready {claim with ctx := who 0 32 .entry}
#guard success.2 && !denied.2 && denied.1.map details == success.1.map details
#guard (denied.1.bind (·.proposal)).isSome
#guard !blocked.2 && blocked.1.isNone
""", ROOT / "formal")

    def test_fee_and_bond_compartments(self):
        check_bundle(_subject() + """
def hiddenBond (r : Service 4) : Service 4 :=
  {r with
    terms := {r.terms with minimum := 7,bond := 29,bondVault := 3},
    funds := {r.funds with pending := 37,due := 123,bonded := 701},last := 9}
def hiddenFee (r : Service 4) : Service 4 :=
  {r with
    terms := {r.terms with fee := 37,feeVault := 3},
    funds := {r.funds with fees := 77,feeCash := 77},last := 9}
def alter (p : Path) (edit : Service 4 → Service 4) :=
  {(sample p) with row := (sample p).row.map edit}
example {x} (ok : CodeOperatorImage.Checked x) :
    report x.file (sample (.claim .paid)) = report x.file (alter (.claim .paid) hiddenBond) ∧
    report x.file (sample (.withdraw .paid)) = report x.file (alter (.withdraw .paid) hiddenFee) := by
  constructor <;> rw [CodeOperatorPrivacy.disclosure ok,CodeOperatorPrivacy.disclosure ok] <;> rfl
#guard (report file (alter (.claim .paid) hiddenFee)).map (·.publications) == some
  [.account 0,.account 0,.account 3,.account 0,.account 3,.account 0,.asset 37,.quantity 77,.scope 0]
#guard (report file (alter (.withdraw .paid) hiddenBond)).map (·.trace.final) == some (.aborted 2 17)
""", ROOT / "formal")

    def test_split_binary_keys_encoded_keys_and_sensitive_fields(self):
        check_bundle(_subject() + r"""
open CodeOperatorRelease (release Chunks)
open PermitFunding (people)
open ClientEcho (utf8)
def encoded := SigningKeys.encode .secret true (people.secret 0)
def sent := [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
def publish (tokens : List String) (names : List String) (before row after : Chunks) :=
  release file (sample (.claim .paid)) (fun _ => row) before after
    ⟨id,id,id⟩ ⟨none,none,tokens⟩ sent [] names
def send (tokens : List String) (names : List String) (a b c : String) :=
  publish tokens names [(true,utf8 a)] [(true,utf8 b)] [(true,utf8 c)]
def splitBytes (v : SigningFiles.Bytes) :=
  publish [encoded] [] [(true,v.take 9)] [(true,(v.drop 9).take 21)] [(true,v.drop 30)]
#guard (send [encoded,"private"] ["private"] "left" "middle" "right").isSome
#guard (send ["private"] ["private"] "left" "middle" "right").isNone
#guard (send [encoded] ["private"] "left" "middle" "right").isNone
#guard (send [encoded,"private"] ["private"] "pr" "iva" "te").isNone
#guard (send [encoded,"ABtail"] ["ABtail"] "A\\u0" "04" "2tail").isNone
#guard (send [encoded] [] "A\\u0" "04" "2tail").isSome
#guard (splitBytes (SigningBoundary.der (people.secret 0))).isNone
#guard (splitBytes (utf8 encoded)).isNone
#guard (publish [encoded] [] [] [] [(false,[])]).isNone
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
