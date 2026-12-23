# SPDX-License-Identifier: Apache-2.0
"""Kernel checks for routing verdicts at the cutoff of each tagged attempt."""

import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_multi_signer import FORMAL, PROGRAM as MIXED

PROGRAM = "import SoraSwap.SignerAudit\n" + MIXED + r"""
namespace MixedExample
open SoraSwap MultiSigner
open SignerAudit (accept accept_iff)

-- A refused attempt still has a routing obligation. Alice has three
-- tagged attempts, of which two committed. Bob has one.
example : accept users timeline = true := (accept_iff ..).mpr valid
example : SignerAudit.report users 0 timeline = [true,true,true] ∧
    SignerAudit.report users 1 timeline = [true] ∧
    SignerAudit.report users 2 timeline = [] := by
  have pass (k n : Nat) (len : (SignerAudit.report users k timeline).length = n) :
      SignerAudit.report users k timeline = List.replicate n true := by
    have all := (SignerAudit.report_iff users k timeline).mpr
      fun l x r eq req => valid l x r eq k req
    exact List.eq_replicate_iff.mpr ⟨len,List.all_eq_true.mp all⟩
  exact ⟨pass 0 3 rfl,pass 1 1 rfl,rfl⟩

-- Bob has no signing event. Neither Alice's key nor Bob's password
-- enables Bob's first three attempts. An exposure enables only the retry.
def retries : List Input :=
  [.invoke bob,.observe (.exposeKey 0),.invoke bob,.observe (.exposePassword 1),
    .invoke bob,.observe (.exposeKey 1),.invoke bob]
example : SignerAudit.report users 1 retries = [false,false,false,true] ∧
    accept users retries = false := by decide +kernel

def exposed : List Input := [.observe (.exposeKey 1),.invoke bob]
def wrongOwner : Directory := fun k => {users k with account := "alice"}
def wrongRoute : Directory := fun k => {users k with resolve := fun _ => some "elsewhere"}
def wrongEntry : Call 3 := {bob with inv := {bob.inv with entry := cover}}
def otherPath : CanonicalRequest.Accepted :=
  ⟨{stakeReq.val with path := [47]},stakeReq.property.networkSize,
    by decide,stakeReq.property.noncePrintable⟩
def untagged : Call 3 := {bob with tag := none}

-- Exposure makes the signature available. It cannot fix a different
-- authority, address resolution, HTTP path or invoked entrypoint.
example : accept users exposed = true ∧ accept wrongOwner exposed = false ∧
    accept wrongRoute exposed = false := by decide +kernel
def routes : List Input :=
  [.observe (.exposeKey 1),.invoke bob,.invoke untagged,.invoke wrongEntry,
    .invoke {bob with tag := some (1,otherPath)},.invoke bob]
example : SignerAudit.report users 1 routes = [true,false,false,true] ∧
    accept users routes = false := by decide +kernel

-- A decoder omitting only the transaction signature cannot pass either.
def withoutSignature : SignerTimeline.Population :=
  {population with fields := fun k bs field =>
    if field = "signature_b64" then none else population.fields k bs field}
example : accept users ([.observe (.exposeKey 1),.invoke bob] :
    List (Step withoutSignature 3)) = false := by decide +kernel

-- Failed ledger admission does not suppress the earlier routing error.
def late : List Input := [.invoke refused,.observe delivery,.invoke refused]
example : journal opening late = [] ∧ accept users late = false := by
  refine ⟨rfl,Bool.eq_false_iff.mpr ?_⟩
  intro all
  have source := key_source (l := []) (x := refused) (r := [.observe delivery,.invoke refused])
    ((accept_iff ..).mp all) rfl (k := 0) (req := BrowserFunding.accepted) rfl
  simp [events] at source

-- The audit sees the association to a named root. Changing the host
-- grant and proposed operations cannot affect that association.
example (grant : Ledger.Admit 3) (ops : List (Ledger.Op 3)) :
    SignerAudit.report users 1
      ([.observe (.exposeKey 1),.invoke {bob with inv := {bob.inv with auth := grant, ops := ops}}]
        : List Input) = SignerAudit.report users 1 exposed := by rfl

-- Foreign activity can change around Bob's failing attempts.
example : SignerAudit.report users 1 retries =
    SignerAudit.report users 1 ([.invoke bob,.invoke bob,.invoke bob,
      .observe (.exposeKey 1),.invoke bob] : List Input) :=
  SignerAudit.independent users rfl

-- Equal numbers of accepted attempts give equal Boolean reports even
-- when the signed bodies and the ledger calls are completely different.
def oneAlice : List Input := [.observe delivery,.invoke alice]
example : SignerAudit.report users 0 oneAlice = SignerAudit.report users 1 exposed := by
  have ok : accept users oneAlice = true := by
    apply (accept_iff ..).mpr
    intro l x r eq k req tag
    simp [oneAlice,List.cons_eq_append_iff] at eq
    obtain ⟨_,rfl,rfl,rfl,_⟩ := eq
    cases tag
    exact routeA List.mem_cons_self
  exact SignerAudit.same_accepted ok (by decide +kernel) rfl

-- A successful decision supplies the timing premise for the approved
-- plan, preserving the original per-instruction evidence.
example : Recorded [cover,farm] users opening timeline :=
  (SignerAudit.checked (entries := [cover,farm]) (by decide +kernel)
    users opening timeline mapped ((accept_iff ..).mpr valid)).1

end MixedExample
"""


class SignerAudit(unittest.TestCase):
    def test_per_attempt_cutoffs(self):
        build_lean_modules("SoraSwap.SignerAudit", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
