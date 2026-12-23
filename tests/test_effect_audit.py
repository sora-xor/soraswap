# SPDX-License-Identifier: Apache-2.0
"""Check exact authorization of synthetic committed batches, including issuance."""

import subprocess
import unittest

from lean_test_support import build_lean_modules
from test_multi_signer import FORMAL, PROGRAM as MIXED

PROGRAM = "import SoraSwap.EffectAudit\n" + MIXED + r"""
namespace MixedExample
open SoraSwap MultiSigner
open BrowserFunding (accepted)

-- A hypothetical host resolves the synthetic address to a test function.
-- This exercises the independent effect check without granting a real
-- cover entrypoint any issuance or registration authority.
def directory : Directory := fun k => {users k with
  resolve := fun addr => if addr = "fixture-cover" then some "fixture.tokens" else none}
def root : AssetAccess.Entry := ⟨"fixture.tokens.fund_reserve",true,.assetOps,
  .both (.both (.write .register) (.write .mint)) (.both (.write .transfer) (.write .burn))⟩
def fresh : Ledger.State 3 := ⟨fun _ => .absent,fun _ => 0,fun _ _ => 0⟩
def reg : Ledger.Op 3 := ⟨9,.registerOnce⟩
def mint : Ledger.Op 3 := ⟨9,.mint 0 12⟩
def pay : Ledger.Op 3 := ⟨9,.transfer 0 1 4⟩
def burn : Ledger.Op 3 := ⟨9,.burn 0 3⟩
def batch := [reg,mint,pay,burn]
def reordered := [reg,mint,burn,pay]
def packet (ops : List (Ledger.Op 3)) : Call 3 := ⟨⟨root,fun _ _ => true,ops⟩,alice.tag⟩
def once (ops : List (Ledger.Op 3)) : List Input := [.observe delivery,.invoke (packet ops)]
def history : List Input :=
  [.observe delivery,.invoke (packet []),.invoke (packet (batch ++ [mint])),.invoke (packet batch)]
def externalSend : Input := .observe (.send 0 (.other (.call BrowserExample.delivery.sent)))

-- The extra mint fails after the first four instructions, rolling back
-- registration. Exactly one complete batch survives the retry.
example : Ledger.run (packet batch).inv.auth fresh (batch ++ [mint]) = none ∧
    journal fresh history = batch.map (Row.mk alice.tag root) ∧
    (ledger fresh history).policy 9 = .closed ∧
    (ledger fresh history).supply 9 = 9 ∧
    (ledger fresh history).balance 9 0 = 5 ∧ (ledger fresh history).balance 9 1 = 4 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Both orders succeed and have identical closing balances.
def balances (xs : List Input) := (List.finRange 3).map ((ledger fresh xs).balance 9)
example : journal fresh (once reordered) = reordered.map (Row.mk alice.tag root) ∧
    balances (once reordered) = balances history ∧
    journal fresh (history ++ [.invoke (packet batch)]) = journal fresh history :=
  ⟨rfl,rfl,rfl⟩

def permit (ops : List (Ledger.Op 3)) (k : Nat) (r : CanonicalRequest.Request) :=
  let q := accepted.val
  if k = 0 ∧ r.network = q.network ∧ r.method = q.method ∧ r.path = q.path ∧
      r.pairs = q.pairs ∧ r.body = q.body ∧ r.timestamp = q.timestamp ∧ r.nonce = q.nonce
  then some ops else none

def audit (xs : List Input) := EffectAudit.accept directory fresh xs (permit batch)

-- Use the proved field recovery, avoiding kernel expansion of the UTF-8
-- parser inside the audit. The hypothetical directory changes only the root.
theorem routedHistory : Timed directory history := by
  intro l x r split k req tag
  simp [history,List.cons_eq_append_iff] at split
  rcases split with ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,⟨rfl,rfl,_⟩ | ⟨_,rfl,rfl,rfl,_⟩⟩⟩ <;> cases tag
  all_goals
    have bound := BrowserExample.bound
    exact ⟨rfl, (routeA (es := [delivery]) List.mem_cons_self).2.1,
      SignedExample.sig,SignedExample.address,"fixture.tokens",SignedExample.method,
      bound.evidence.signature,bound.authority,bound.address,bound.entry,rfl,rfl⟩

theorem posted : EffectAudit.batches fresh (SignerAudit.inputs history) = [packet batch] := rfl

theorem audit_ok : EffectAudit.accept directory fresh history (permit batch) = true := by
  simp only [EffectAudit.accept, EffectAudit.replay, SignerAudit.replay_eq, posted,
    Bool.and_eq_true, SignerAudit.accept_iff]
  refine ⟨⟨routedHistory, rfl⟩, ?_⟩
  simp [EffectAudit.permitted, history, SignerAudit.inputs, SignerAudit.projectStep, delivery,
    packet, alice, SpendAudit.unexposed, SpendAudit.consistent, permit, BrowserFunding.accepted]
  right
  let q := BrowserExample.delivery.sent.req
  change decide (q.network = q.network ∧ q.method = q.method ∧ q.path = q.path ∧
    q.pairs = q.pairs ∧ q.body = q.body ∧ q.timestamp = q.timestamp ∧ q.nonce = q.nonce) = true
  exact decide_eq_true ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Instantiate the certificate on the concrete accepted history.
example : EffectAudit.expected (permit batch) [packet batch] = batch.map (root, ·) := by
  rw [← posted,EffectAudit.authorized audit_ok]
  rfl

-- Every altered batch must actually commit to make the negative test count.
def rejects (ops : List (Ledger.Op 3)) :=
  (Ledger.run (packet ops).inv.auth fresh ops).isSome && !audit (once ops)

-- Registration cannot be repeated, so use two funded payments for a
-- replay that really does commit twice under one signing message.
def first : List Input := [.observe delivery,.invoke alice]
def repeated : List Input := first ++ [.observe delivery,.invoke alice]
example : journal opening repeated = [aRow,aRow] := rfl

def verdicts : List (String × Bool) := [
  ("register, mint, transfer, burn", audit (once batch)),
  ("empty and rolled-back calls consume nothing", audit history),
  ("already registered retry fails atomically", audit (history ++ [.invoke (packet batch)])),
  ("empty call still needs prior signing", !audit (.invoke (packet []) :: history)),
  ("no permit for registration alone",
    !EffectAudit.accept directory fresh (once [reg]) (fun _ _ => none)),
  ("different asset", rejects (batch.map fun op => {op with asset := 10})),
  ("wrong mint amount", rejects [reg,⟨9,.mint 0 13⟩,pay,burn]),
  ("wrong recipient", rejects [reg,mint,⟨9,.transfer 0 2 4⟩,burn]),
  ("wrong transfer amount", rejects [reg,mint,⟨9,.transfer 0 1 5⟩,burn]),
  ("different burn account", rejects [reg,mint,pay,⟨9,.burn 1 3⟩]),
  ("wrong burn amount", rejects [reg,mint,pay,⟨9,.burn 0 2⟩]),
  ("same balances, different order", rejects reordered),
  ("missing final burn", rejects [reg,mint,pay]),
  ("extra self-transfer", rejects (batch ++ [⟨9,.transfer 0 0 1⟩])),
  ("untagged commit", !audit [.observe delivery,.invoke {packet batch with tag := none}]),
  ("password and unrelated key", audit (history ++ [.observe (.exposePassword 0),
    .observe (.exposeKey 1)])),
  ("later disclosure", !audit (history ++ [.observe (.exposeKey 0)])),
  ("another signing route", !audit (history ++ [externalSend])),
  ("one payment", EffectAudit.accept users opening first (permit [aOp])),
  ("two payments", !EffectAudit.accept users opening repeated (permit [aOp]))]

#eval verdicts.filterMap fun (name, ok) => if ok then none else some name

end MixedExample
"""


class EffectAudit(unittest.TestCase):
    def test_ordered_committed_effects(self):
        build_lean_modules("SoraSwap.EffectAudit", "SoraSwap.BrowserFunding")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=FORMAL, text=True, input=PROGRAM, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), "[]")


if __name__ == "__main__":
    unittest.main()
