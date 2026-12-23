# SPDX-License-Identifier: Apache-2.0
"""Exercise two browser environments around one synthetic reserve transfer."""

from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import SoraSwap.SettlementPrivacy
import SoraSwap.RosterExamples

namespace SettlementCheck
open SoraSwap
open CredentialExamples (users send fixture payment)
open BrowserExample (delivery context)
open ClientEcho (utf8)
open SignerTimeline (Event)
open ProfileGuard (Registry Login)

-- The call and signing key are identical across profiles. Rebuild the
-- second successful browser delivery with another requested environment.
def prep : BrowserSubmission.Preparation :=
  { BrowserExample.prep with raw := { BrowserExample.raw with
      scope := {BrowserExample.raw.scope with requestedEnv := "local", signerEnv := "local"} } }

def exchange : Protocol.Exchange (DetachedSigning.Projection.digest SignedExample.blake) :=
  {BrowserExample.exchange with
    draft := prep.draft
    reached := BrowserExample.reached
    native := BrowserExample.exchange.native}

def localInput : BrowserSubmission.Input context :=
  {BrowserExample.input with prep, native := fun _ _ => ⟨exchange,rfl⟩}

theorem success : localInput.send = some (exchange,BrowserExample.wire) := by
  have destination : localInput.attempt.destination = some BrowserExample.endpoint :=
    BrowserExample.destination
  have recorded : BrowserSignatures.record localInput.attempt = some exchange := by
    unfold BrowserSignatures.record
    split
    · rename_i missing
      rw [destination] at missing
      exact nomatch missing
    · rfl
  exact (BrowserSubmission.Input.send_iff ..).mpr
    ⟨recorded, ((BrowserSubmission.Input.send_iff ..).mp BrowserExample.success).2⟩

def second : BrowserSubmission.Delivery context :=
  ⟨localInput,exchange,BrowserExample.wire,success,delivery.decoded⟩

def later : Event users := .send 1 (.browser second)

example : ProfileHistory.name delivery.sent = "testnet" ∧
    ProfileHistory.name second.sent = "local" ∧ second.sent.req = delivery.sent.req :=
  ⟨rfl,rfl,rfl⟩

-- One committed reserve transfer and two observed sends under aliases.
def steps : List (MultiSigner.Step users 2) := payment ++ [.observe later]
def history := MultiSigner.events steps
def ticket : PrincipalLimits.Ticket 2 :=
  ⟨users.verification 0,SharedCheckExamples.req.val,[((7,.debit 0),SignedFunding.unit)]⟩

example : history = [send,later] ∧
    PostedHistory.posted SharedCheckExamples.opening steps =
      [PostedHistory.batch (SharedCheckExamples.pay 0)] :=
  ⟨rfl,rfl⟩

def first : Login := ("alpha","first-private-value")
def next : Login := ("beta","second-private-value")
def reader : Login := ("read","idle-private-value")
def signer := delivery.sent.call.secret
def memo := "settlement-private-memo"
def reserve := SigningKeys.encode .secret true (fixture 86)
def silent := SigningKeys.encode .secret true (fixture 88)
def selection : PrincipalPrivacy.Selection :=
  ⟨RosterExamples.lookup,⟨id,id,id⟩,⟨some signer,some first,[reserve,memo]⟩,[2],[memo]⟩
def roster (localPair : Login) : Registry :=
  [("testnet",⟨some signer,some first⟩),("local",⟨some signer,some localPair⟩),
   ("idle",⟨some silent,none⟩),("reader",⟨none,some reader⟩)]
def registry := roster next

def inputs (a b : Option Login) (visible : Privacy.Bytes := []) : PrincipalAudit.Inputs users :=
  fun i =>
    let auth := if i = 0 then a else b
    ⟨selection.encoding,
     fun _ => ⟨[],[],[],if i = 0 then visible else [],auth.map (utf8 ∘ ProfileProxy.joined)⟩,
     fun _ => SignedExample.payload⟩
def good := inputs (some first) (some next)
def common := inputs (some first) (some first)
def fixed := SettlementPrivacy.accept (p := users) (SettlementPrivacy.fixed selection)
def server (r : Registry) := SettlementPrivacy.accept (p := users) (SettlementPrivacy.server selection r)
def dirty (x : Privacy.Bytes) := inputs (some first) (some next) x
def basicKey : Login := ("beta",reserve)
def keyRequest := inputs (some first) (some basicKey)

example : server registry common history = false := by
  refine SettlementPrivacy.mismatch (k := 1) (d := second)
    (List.mem_cons_of_mem _ List.mem_cons_self) ?_
  change some (utf8 (ProfileProxy.joined first)) ≠ some (utf8 (ProfileProxy.joined next))
  decide +kernel

def checks : List (String × Bool) := [
  ("permitted reserve payment", PrincipalAudit.accept PermitFunding.users SharedCheckExamples.opening
    steps PermitFunding.permit good [ticket]),
  ("both logins", server registry good history),
  ("invalid idle login", !server (("invalid",⟨none,some ("bad:name","nonempty")⟩) :: registry) good []),
  ("invalid idle password", !server (("invalid",⟨none,some ("a","")⟩) :: registry) good []),
  ("colon in local password", server (roster ("local","a:b-long"))
    (inputs (some first) (some ("local","a:b-long"))) history),
  ("fixed pair on matching profiles", fixed common history && server (roster first) common history),
  ("first login alone", fixed good [send]),
  ("fixed login cannot cover both", !fixed good history),
  ("original fixed check", !PrincipalPrivacy.accept selection good history),
  ("swapped", !server registry (inputs (some next) (some first)) history),
  ("repeated first pair", !server registry common history),
  ("missing local login", !server registry (inputs (some first) none) history),
  ("unregistered testnet", !server registry.tail good history),
  ("unregistered alias with matching pair", !server ((roster first).take 1) common history),
  ("idle registry key", !server registry (dirty ((fixture 88).val ++ [18])) [send]),
  ("idle login", !server registry (dirty (utf8 reader.2)) [send]),
  ("later login in earlier field", !server registry (dirty (utf8 next.2)) history),
  ("private text", !server registry (dirty (utf8 memo)) [send]),
  ("principal key", !server registry (dirty (fixture 86).val) [send]),
  ("server-only audit cannot see principal key", ProfileHistory.audit (roster basicKey) keyRequest [later]),
  ("principal key in local login", !server (roster basicKey) keyRequest [later]),
  ("active key in local login", !server (roster ("beta",signer))
    (inputs (some first) (some ("beta",signer))) [later]),
  ("late password exposure", !server registry good (history ++ [.exposePassword 9])),
  ("late signing key exposure", !server registry good (history ++ [.exposeKey 1]))]
#eval checks.filterMap fun (name, ok) => if ok then none else some name
end SettlementCheck
"""


class SettlementPrivacy(unittest.TestCase):
    def test_shared_signer_with_distinct_http_logins(self):
        build_lean_modules("SoraSwap.SettlementPrivacy", "SoraSwap.RosterExamples")
        result = subprocess.run(
            ["lake", "env", "lean", "-s262144", "-DwarningAsError=true", "-DautoImplicit=false",
             "--stdin"],
            cwd=FORMAL, input=PROGRAM, capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "[]")


if __name__ == "__main__":
    unittest.main()
