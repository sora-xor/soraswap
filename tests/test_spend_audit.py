# SPDX-License-Identifier: Apache-2.0
"""Exercise the spending decision on synthetic browser and ledger histories."""

import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_multi_signer import FORMAL, PROGRAM as MIXED

PROGRAM = "import SoraSwap.SpendAudit\n" + MIXED + r"""
namespace MixedExample
open SoraSwap MultiSigner
open BrowserFunding (accepted)
open SignedFunding (unit)
open CanonicalRequest (Request signed)

def paid : List Input := [.observe delivery,.invoke refused,.invoke alice]
def untagged : Call 3 := {alice with tag := none}
def externalSend : Input := .observe (.send 0 (.other (.call BrowserExample.delivery.sent)))
def twice : List Input := paid ++ [.invoke alice]
def bundled : List Input :=
  [.observe delivery,.invoke {alice with inv := {alice.inv with ops := [aOp,aOp]}}]

-- Establish which rows committed before evaluating the spending policy.
-- Equal journals can arise from two calls or from one two-leg call.
example : journal opening paid = [aRow] ∧ journal opening twice = [aRow,aRow] ∧
    journal opening bundled = [aRow,aRow] ∧
    JointBudget.outside [0] 7 0 (journal opening (paid ++ [.invoke untagged])) = unit ∧
    SignedBudget.charges 7 0 opening (project 0 bundled) = [⟨accepted,2 * unit⟩] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def audit (xs : List Input) (keys : List Nat := [0]) (cap : Nat := unit)
    (permits : List Request := [accepted.val]) : Bool :=
  SpendAudit.accept users keys 7 0 opening xs (fun _ _ => cap)
    (fun k => if k = 0 then permits else [])

-- Exercise collisions independently of the payment fixture's SHA-256.
def lengthOnly : SignerAudit.Hashes := fun _ bs => bs.length.toUInt8 :: List.replicate 31 85
def collision : Request :=
  {accepted.val with body := accepted.val.body ++ List.replicate 256 0}

-- Only the release, its route marker and the invocations survive.
abbrev RowInput := SignerAudit.Input 3
def redacted : List RowInput :=
  [.release 0 accepted.val true,.invoke refused,.invoke alice]
def checkRows (ys : List RowInput) : Bool :=
  SpendAudit.replay population.sha population.fields users [0] 7 0 opening ys
    (fun _ _ => unit) (fun k => if k = 0 then [accepted.val] else [])
def synthetic (ys : List RowInput) (permits : List Request) : Bool :=
  SpendAudit.replay lengthOnly population.fields users [0] 7 0 opening ys
    (fun _ _ => unit) (fun k => if k = 0 then permits else [])

example : SignerAudit.inputs paid = redacted := rfl
example : checkRows redacted = audit paid :=
  SpendAudit.replay_eq users [0] 7 0 opening paid (fun _ _ => unit)
    (fun k => if k = 0 then [accepted.val] else [])
example (xs : List Input) : audit (xs ++ [.observe (.exposePassword 0)]) = audit xs := by
  unfold audit
  apply SpendAudit.independent rfl rfl
  simp [SignerAudit.inputs,SignerAudit.projectStep]

-- Evaluate the full byte comparisons once in the interpreter. Only the
-- names of failed checks are printed.
def verdicts : List (String × Bool) := [
  ("replay from restricted inputs", checkRows redacted),
  ("replay with missing release", !checkRows [.invoke refused,.invoke alice]),
  ("replay with late release", !checkRows [.invoke alice,.release 0 accepted.val true]),
  ("replay with wrong signing route", !checkRows [.release 0 accepted.val false,.invoke alice]),
  ("replay with wrong signer", !checkRows [.release 1 accepted.val true,.invoke alice]),
  ("replay with exposed key", !checkRows (redacted ++ [.exposure 0])),
  ("replay with changed body", !checkRows [.release 0 collision true,.invoke alice]),
  ("replay with colliding release", !synthetic [.release 0 collision true,.invoke alice] [accepted.val]),
  ("refusal then successful retry", audit paid),
  ("refusal uses no permit", audit [.observe delivery,.invoke refused] (permits := [])),
  ("refusal still needs prior signing", !audit (.invoke refused :: paid)),
  ("another exact delivery", audit (paid ++ [.observe delivery])),
  ("other key and own password", audit (paid ++ [.observe (.exposeKey 1),
    .observe (.exposePassword 0)])),
  ("later key exposure", !audit (paid ++ [.observe (.exposeKey 0)])),
  ("matching external release", !audit (paid ++ [externalSend])),
  ("external route alone passes routing", SignerAudit.accept users [externalSend,.invoke alice]),
  ("external route alone fails spending", !audit [externalSend,.invoke alice]),
  ("untagged committed debit", !audit (paid ++ [.invoke untagged])),
  ("key outside selection", !audit paid (keys := [1])),
  ("repeated key", !audit paid (keys := [0,0])),
  ("missing permit", !audit paid (permits := [])),
  ("repeated permit", !audit paid (permits := [accepted.val,accepted.val])),
  ("different SHA-256 messages", decide (
    signed (population.sha 0) collision ≠ signed (population.sha 0) accepted.val)),
  ("synthetic collision", decide (collision.body ≠ accepted.val.body ∧
    signed (lengthOnly 0) collision = signed (lengthOnly 0) accepted.val)),
  ("synthetic exact permit", synthetic redacted [accepted.val]),
  ("synthetic wrong body", !synthetic redacted [collision]),
  ("wrong body", !audit paid (permits := [collision])),
  ("distinct signing messages", audit paid (permits := [accepted.val,collision])),
  ("duplicate signing message", !synthetic redacted [accepted.val,collision]),
  ("below charge", !audit paid (cap := unit - 1)),
  ("combined amount over limit", !audit bundled),
  ("one permit covers one batch", audit bundled (cap := 2 * unit)),
  ("same rows split across replayed calls", !audit twice (cap := 2 * unit))]

#eval verdicts.filterMap fun (name, ok) => if ok then none else some name

end MixedExample
"""


class SpendAudit(unittest.TestCase):
    def test_browser_permits_and_gross_debits(self):
        build_lean_modules("SoraSwap.SpendAudit", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "[]")


if __name__ == "__main__":
    unittest.main()
