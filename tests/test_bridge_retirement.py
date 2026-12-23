# SPDX-License-Identifier: Apache-2.0
"""Local retirement of synthetic SCCP claims against a funded vault."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_bridge_commit import MODEL, _image
from check_asset_access import check_bundle

FORMAL = Path(__file__).resolve().parents[1] / "formal"
IMPORT = "import SoraSwap.CodeBridgeRetirement\n"
FIXTURE = """
open BridgeClaims (Payout units)
open BridgeRetirement (Permit Item Book assigned review trace)
def funds : Ledger.State 4 :=
  ⟨fun _ => .closed,fun a => if a = 10 then 15 * 10^19 else 0,
   fun a i => if a = 10 ∧ i = 0 then 15 * 10^19 else 0⟩
def lock := Settlement.settle catalog controls grant (initial funds) (send 4 70 (15 * 10^19))
def opening : Book 4 := ⟨lock.getD (initial funds),[80]⟩

-- The two aliases share reserve key 7. Gross retires the fee and recipient legs together.
def a : Payout := ⟨81,8,2,9,51,61,2,4⟩
def b : Payout := ⟨82,9,3,3,52,62,1,3⟩
def permit (x : Payout) (r id : Nat) : Permit 4 := ⟨x,id,r,7,1,3⟩
-- Forbid all local ledger operations. Only a vault self-release can pass.
def item (x : Payout) (r id : Nat) : Item 4 := ⟨x,recv r id (units x) 1,controls,deny⟩
def approvals := [permit a 4 71,permit b 5 72]
def claims := [item a 4 71,item b 5 72]
def plain := Settlement.settle catalog
def schedule := BridgeRetirement.run plain catalog 10
def closed := (schedule opening approvals claims).getD opening
def large : Payout := ⟨83,8,2,9,53,63,0,9⟩
def rotated : Item 4 := {item a 4 71 with controls := {controls with proofAuthority := 2}}
def substitute := {a with burn := 85}
"""


class BridgeRetirementTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeBatch", "SoraSwap.CodeBridgeRetirement")

    def test_paid_gross_retires_both_aliases_once(self):
        check_bundle(IMPORT + MODEL + FIXTURE + """
example : lock = some opening.cash := rfl
theorem paid : schedule opening approvals claims = some closed := rfl
example : review plain catalog 10 opening approvals claims = (closed,true) :=
  BridgeRetirement.reviewed.mpr paid
example : closed.cash.ledger = opening.cash.ledger ∧ closed.cash.outbound = opening.cash.outbound ∧
    closed.cash.nextNonce = opening.cash.nextNonce ∧ ∀ k, closed.cash.locked k +
      BridgeRetirement.total approvals k = opening.cash.locked k := (trace paid).cash
example : opening.cash.locked 7 = 15 * 10^19 ∧ closed.cash.locked 7 = 8 * 10^19 ∧
    closed.cash.ledger.balance 10 1 = 15 * 10^19 ∧ closed.cash.ledger.supply 10 = 15 * 10^19 ∧
    closed.burns = [82,81,80] ∧ closed.cash.consumed 71 = true ∧ closed.cash.consumed 72 = true ∧
    closed.cash.consumed 73 = false := by decide +kernel

-- Both variants pass on a clean book. Each reuses one identifier across the route alias.
example : (schedule opening [permit a 5 73] [item a 5 73]).isSome = true := rfl
example : (schedule opening [permit substitute 5 71] [item substitute 5 71]).isSome = true := rfl
example : review plain catalog 10 closed [permit a 5 73] [item a 5 73] = (closed,false) :=
  BridgeRetirement.replay paid (.inl ⟨81,by decide +kernel,by decide +kernel⟩)
example : review plain catalog 10 closed [permit substitute 5 71] [item substitute 5 71] =
    (closed,false) := BridgeRetirement.replay paid (.inr ⟨71,by decide +kernel,by decide +kernel⟩)
example : schedule closed [permit a 5 73] [item a 5 73] = none := rfl
example : schedule closed [permit substitute 5 71] [item substitute 5 71] = none := rfl
example : review plain catalog 10 opening [permit a 4 71, permit a 5 73]
    [item a 4 71, item a 5 73] = (opening,false) := rfl
example : review plain catalog 10 opening [permit a 4 71, permit b 5 71]
    [item a 4 71, item b 5 71] = (opening,false) := rfl

-- The suffix fits alone but exceeds the remaining reserve after the approved prefix.
example : (schedule opening [permit large 5 73] [item large 5 73]).isSome = true := rfl
example : review plain catalog 10 opening (approvals ++ [permit large 5 73])
    (claims ++ [item large 5 73]) = (opening,false) :=
  BridgeRetirement.rollback rfl paid rfl
""", FORMAL)

    def test_every_payout_field_and_proof_authority(self):
        check_bundle(IMPORT + MODEL + FIXTURE + """
-- Keep the call amount consistent with each changed payout, including the gross mutation.
def altered : List Payout := [
  {a with burn := 86}, {a with network := 9}, {a with revision := 3}, {a with face := 10},
  {a with sender := 54}, {a with recipient := 64}, {a with fee := 1}, {a with gross := 5}]
example : altered.all (fun x =>
    (schedule opening [permit x 4 71] [item x 4 71]).isSome &&
    (schedule opening [permit a 4 71] [item x 4 71]).isNone) = true := by decide +kernel
example : schedule opening approvals claims.reverse = none := rfl
example : schedule opening approvals [item a 4 71] = none := rfl
example : schedule opening [permit a 4 71] claims = none := rfl
example : schedule opening [permit a 4 71] [{item a 4 71 with call := recv 4 71 4 1}] = none := rfl
example : schedule opening [permit a 4 71]
    [{item a 4 71 with call := recv 4 71 (BridgeClaims.net a) 1}] = none := rfl
example : schedule opening [permit a 4 71]
    [{item a 4 71 with call := recv 4 71 (units a) 2,auth := grant}] = none := rfl
example : assigned catalog 10 (permit a 4 71) rotated = true := rfl
example : schedule opening [permit a 4 71] [rotated] = none := rfl
example : schedule opening [{permit a 4 71 with authority := 2}] [item a 4 71] = none := rfl
example : (schedule opening [{permit a 4 71 with authority := 2}]
    [{rotated with call := ⟨4,71,units a,.receive 2 1⟩}]).isSome = true := rfl
""", FORMAL)

    def test_synthetic_bridge_image_and_certified_prefixes(self):
        check_bundle(IMPORT + _image() + FIXTURE + """
-- The image is synthetic. The checked-file result below separately exercises the theorem.
def audit (z : Encoding) := review (execute image z catalog) catalog 10
def result := audit compact opening approvals claims
#guard result.2 && result.1.burns == [82,81,80] && result.1.cash.locked 7 == 8 * 10^19
#guard result.1.cash.consumed 71 && result.1.cash.consumed 72 && !result.1.cash.consumed 73
#guard result.1.cash.ledger.supply 10 == 15 * 10^19 && result.1.cash.ledger.balance 10 1 == 15 * 10^19
#guard (run image compact catalog controls deny opening.cash (item a 4 71).call).map Prod.snd == some none
#guard (audit explicit opening approvals claims).2
#guard !(audit explicit result.1 [permit a 5 73] [item a 5 73]).2
#guard !(audit compact result.1 [permit substitute 5 71] [item substitute 5 71]).2
#guard !(audit explicit opening [permit a 4 71] [rotated]).2
def failed := audit compact opening (approvals ++ [permit large 5 73]) (claims ++ [item large 5 73])
#guard !failed.2 && failed.1.burns == [80] && failed.1.cash.locked 7 == 15 * 10^19
#guard !failed.1.cash.consumed 71 && !failed.1.cash.consumed 72 && !failed.1.cash.consumed 73

example {g} (ok : CodeBridgeImage.Checked g) (z : Encoding) :
    ∃ u, BridgeRetirement.Trace catalog 10 opening (approvals.take 1) (claims.take 1) u ∧
      BridgeRetirement.Trace catalog 10 u (approvals.drop 1) (claims.drop 1) closed := by
  have pass : review (execute g.file z catalog) catalog 10 opening approvals claims = (closed,true) :=
    (CodeBridgeRetirement.exactReview ok).trans rfl
  exact CodeBridgeRetirement.prefixes ok pass 1
""", FORMAL)


if __name__ == "__main__":
    unittest.main()
