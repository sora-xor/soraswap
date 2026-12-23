# SPDX-License-Identifier: Apache-2.0
"""Exercise one-use principal limits and browser evidence on synthetic Lean histories."""

from pathlib import Path
import subprocess
import unittest

from lean_test_support import build_lean_modules


FORMAL = Path(__file__).resolve().parents[1] / "formal"

PROGRAM = r"""
import SoraSwap.PrincipalAudit
import SoraSwap.PrincipalCheckpoint
import SoraSwap.SharedCheckExamples

namespace PrincipalFixture
open SoraSwap
open PrincipalLimits (Ticket Bucket run)
open PostedHistory (Batch batch posted)
open SharedCheckExamples (opening entry req browser pay keys small outsider)
open SignedFunding (start unit)
open PermitFunding (people users payment history permit)
open MultiSigner (Step Call ledger)

abbrev Limits := List (Bucket 2 × Nat)
abbrev History := List (Step people 2)

-- These ledger instructions exercise the limit checker alone. They do
-- not describe issuance permissions of the cover contract.
def mixed : List (Ledger.Op 2) :=
  [⟨8,.registerOnce⟩,⟨8,.mint 0 13⟩,⟨8,.burn 0 3⟩,⟨8,.transfer 0 0 2⟩,
   ⟨8,.transfer 0 1 5⟩,⟨8,.transfer 1 0 5⟩,⟨7,.transfer 0 1 6⟩]

def limits (reg mint burn payer other base : Nat) : Limits :=
  [((8,.register),reg),((8,.mint),mint),((8,.burn),burn),((8,.debit 0),payer),
   ((8,.debit 1),other),((7,.debit 0),base)]

def exactLimits := limits 1 13 3 10 5 6
def ticket (b : UInt8) : Ticket 2 := ⟨keys 0,(small b).val,exactLimits⟩
def draw (k : Nat) (b : UInt8) : Batch 2 := ⟨"fixture",some (k,(small b).val),mixed⟩
def covers (ls : Limits) :=
  (run keys [{ticket 1 with limits := ls}] [draw 0 1]).isSome

-- The burn needs both a source debit and a burn limit. The self transfer
-- costs two more, even though it makes no change to the balance.
example : (Ledger.run SignedFunding.allow opening mixed).isSome = true := rfl
example : covers exactLimits = true ∧
    covers (limits 0 13 3 10 5 6) = false ∧
    covers (limits 1 12 3 10 5 6) = false ∧
    covers (limits 1 13 2 10 5 6) = false ∧
    covers (limits 1 13 3 9 5 6) = false ∧
    covers (limits 1 13 3 10 4 6) = false ∧
    covers (limits 1 13 3 11 5 5) = false ∧
    covers (exactLimits.drop 1) = false ∧
    covers (((8,.burn),3) :: exactLimits) = false := by decide +kernel

-- With no other instruction touching this wallet, both checks must
-- still run. A debit on a different account cannot cover the burn.
def burnOnly (ls : Limits) :=
  (run keys [{ticket 1 with limits := ls}] [{draw 0 1 with ops := [⟨7,.burn 0 3⟩]}]).isSome
example : burnOnly [((7,.burn),3),((7,.debit 0),3)] = true ∧
    burnOnly [((7,.debit 0),3)] = false ∧
    burnOnly [((7,.burn),3),((7,.debit 1),3)] = false := by decide +kernel

-- A registered asset and a minted asset both need the right identifier.
def issue (a : Ledger.Asset) :=
  (run keys [ticket 1] [{draw 0 1 with ops := [⟨a,.registerOnce⟩,⟨a,.mint 0 13⟩]}]).isSome
example : issue 8 = true ∧ issue 9 = false := by decide +kernel

-- Keys 0 and 1 alias. Key 2 is distinct and can carry its own allowance
-- for the identical request. Return all and only the unused tickets.
def otherKey := {ticket 2 with key := keys 2}
def book := [ticket 1,ticket 2,otherKey,ticket 3]
example : run keys book [draw 1 2] = some [ticket 1,otherKey,ticket 3] ∧
    run keys book [draw 2 2,draw 0 2,draw 1 3] = some [ticket 1] ∧
    run keys book [draw 0 2,draw 1 2] = none ∧
    run keys book [draw 2 1] = none ∧ run keys book [draw 0 4] = none ∧
    run keys book [{draw 0 1 with tag := none}] = none ∧
    run keys (ticket 2 :: book) [draw 0 1] = none ∧
    run keys ({ticket 2 with limits := []} :: book) [] = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Use the signed cover fixture, with two units available so that both
-- payments actually commit. Failed attempts leave the same ticket usable.
def clean (k : Nat) : SignerJournal.Inputs (people.context k) :=
  ⟨⟨id,id,id⟩,fun _ => ⟨[],[],[],[],none⟩,fun _ => SignedExample.payload⟩
def dirty (k : Nat) := {clean k with initial := fun _ => SignedExample.sk.val}
def dirtyAlias (k : Nat) := if k = 1 then dirty k else clean k
def funding : Ticket 2 := ⟨people.verification 0,req.val,[((7,.debit 0),unit)]⟩
def once := history entry
def twice : History := once ++ [.invoke (pay 0)]
def extra : History := once ++ [.observe (browser 1)]
def alias : History := extra ++ [.invoke (pay 1)]
def exposed : History := once ++ [.observe (.exposeKey 1)]
def late : History := [.invoke (pay 0),.observe (browser 0)]
def change (ops : List (Ledger.Op 2)) : Call 2 := {(pay 0) with inv := {(pay 0).inv with ops}}
def trial (ops : List (Ledger.Op 2)) : History := [.observe (browser 0),.invoke (change ops)]
def failed := trial [payment,payment,payment]
def retry : History := failed ++ [.invoke (pay 0)]
def eitherProfile (k : Nat) (q : CanonicalRequest.Request) :=
  if k ≤ 1 then permit 0 q else none

example : posted opening twice = [batch (pay 0),batch (pay 0)] ∧
    posted opening alias = [batch (pay 0),batch (pay 1)] ∧
    posted opening retry = [batch (pay 0)] ∧ posted opening late = [batch (pay 0)] ∧
    posted start twice = [batch (pay 0)] ∧ (ledger opening twice).balance 7 0 = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A rollback consumes neither a stamp nor a ticket. The next payment
-- actually posts, so it needs a capture even with a sufficient ticket.
def checkpoint : PrincipalCheckpoint.Checkpoint 2 := ⟨⟨opening,[]⟩,[funding]⟩
example : PrincipalCheckpoint.advance 369 SignedExample.network checkpoint failed [] =
      some checkpoint ∧
    posted opening once = [batch (pay 0)] ∧
    PrincipalCheckpoint.advance 369 SignedExample.network checkpoint once [] = none ∧
    PrincipalCheckpoint.advance 369 SignedExample.network checkpoint retry [] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- The browser fixture names its account "alice". Its body and request
-- agree with the payment but the native account check must reject it.
def observed := WireList.capture BrowserExample.delivery
def rejectedCapture :=
  (run people.verification [funding] (posted opening once)).isSome &&
  decide (observed.body = funding.request.body) &&
  !WireCheck.identity 369 funding.key observed.body observed.frame &&
  (PrincipalCheckpoint.advance 369 SignedExample.network checkpoint once [observed]).isNone

-- Synthetic ordered payments with a full refund. Both orders commit,
-- restore the opening balance and consume two units per source.
def refund : Ledger.Op 2 := ⟨7,.transfer 1 0 unit⟩
def roundTrip := [payment,refund,payment,refund]
def reordered := [payment,payment,refund,refund]
def policy (k : Nat) (q : CanonicalRequest.Request) := (permit k q).map fun _ => roundTrip
def cap (q : Nat) : Ticket 2 := {funding with limits := [((7,.debit 0),q),((7,.debit 1),2*unit)]}
def full := cap (2*unit)
example : posted opening (trial roundTrip) = [batch (change roundTrip)] ∧
    posted opening (trial reordered) = [batch (change reordered)] ∧
    (ledger opening (trial roundTrip)).balance 7 0 = opening.balance 7 0 ∧
    (ledger opening (trial reordered)).balance 7 0 = opening.balance 7 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

def check (xs : History) := PrincipalAudit.accept users opening xs
-- Both histories have a matching request in the final channel. Neither
-- order nor multiplicity follows from the existence of that request.
def matched (xs : History) :=
  let ch := TimedHistory.channel (MultiSigner.signer users 0) (MultiSigner.events xs)
  CheckedDebits.accept (clean 0) ch 7 0 opening (TimedHistory.calls (MultiSigner.project 0 xs))

def wrong (op : Ledger.Op 2) :=
  (run people.verification [funding] (posted opening (trial [op]))).isSome &&
  (posted opening (trial [op])).length == 1 && !check (trial [op]) permit clean [funding]

-- Evaluate the browser codecs and fragment checks in the interpreter.
-- Only the names of failures are printed.
def verdicts : List (String × Bool) := [
  ("missing native account binding", rejectedCapture),
  ("one authorized send", check once permit clean [funding]),
  ("failed retry", PrincipalAudit.accept users start twice permit clean [funding]),
  ("failure needs no ticket", check failed permit clean []),
  ("rollback before success", check retry permit clean [funding]),
  ("two committed payments", matched twice && !check twice permit clean [funding]),
  ("same key under two profiles", EffectAudit.accept users opening alias eitherProfile &&
    !check alias eitherProfile clean [funding]),
  ("alias exposure after one payment", EffectAudit.accept users opening exposed permit &&
    !check exposed permit clean [funding]),
  ("late browser", matched late && !check late permit clean [funding]),
  ("dirty initial field", !check once permit dirty [funding]),
  ("later browser is screened too", check extra permit clean [funding] &&
    !check extra permit dirtyAlias [funding]),
  ("wrong public key", !check once permit clean [{funding with key := outsider}]),
  ("changed nonce", !check once permit clean
    [{funding with request := {req.val with nonce := req.val.nonce ++ [90]}}]),
  ("missing ticket", !check once permit clean []),
  ("missing permit", !check once (fun _ _ => none) clean [funding]),
  ("wrong amount within limit", wrong ⟨7,.transfer 0 1 (unit - 1)⟩),
  ("wrong recipient within limit", wrong ⟨7,.transfer 0 0 unit⟩),
  ("ordered refunds", check (trial roundTrip) policy clean [full]),
  ("reordered refunds", !check (trial reordered) policy clean [full]),
  ("refund does not restore limit", !check (trial roundTrip) policy clean [cap (2*unit-1)])]

#eval verdicts.filterMap fun (name, ok) => if ok then none else some name
end PrincipalFixture
"""

REPLAY = r"""
import SoraSwap.PrincipalReplay
import SoraSwap.SharedCheckExamples
import SoraSwap.SourceIssuance

namespace SaleReplay
open SoraSwap
open SourceIssuance (entry env key batch opening created)
open PrincipalLimits (Ticket)
open PrincipalReplay (replay)
open SharedCheckExamples (keys small)
open SaleIssuance.Projection (unit)

def rules : List AssetPath.Rule :=
  [⟨entry,AssetRoutes.«launchpad.sale_factory.create_token_sale»⟩]
def approval (mint debit : Nat) : Ticket 3 :=
  ⟨keys 0,key.2,[((20,.register),1),((20,.mint),mint),((20,.debit 1),debit)]⟩
def full := approval (10 * unit) unit
def spare : Ticket 3 := ⟨keys 0,(small 7).val,[((20,.mint),unit)]⟩

-- Reconstruct the three operations from the request and source path.
-- The independent spare allowance cannot pay for a short mint limit.
theorem calculated : SourceAudit.calculate (env [entry] rules) key = some batch :=
  SourceIssuance.calculated (by decide +kernel)

set_option maxRecDepth 8192 in
example : replay (env [entry] rules) keys opening [full,spare] [key] =
      some (created.ledger,[spare]) ∧
    replay (env [entry] rules) keys opening [approval (10 * unit - 1) unit,spare] [key] = none ∧
    replay (env [entry] rules) keys opening [approval (10 * unit) (unit - 1)] [key] = none ∧
    replay (env [entry] rules) keys opening [full] [key,key] = none ∧
    replay (env [entry] rules) keys created.ledger [full] [key] = none := by
  simp only [replay,SourceAudit.reconstruct,List.mapM_cons,List.mapM_nil,calculated,
    Option.bind_eq_bind,Option.bind_some]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
end SaleReplay
"""


CROSS_PROFILE = r"""
import SoraSwap.PrincipalSettlement
import SoraSwap.RosterExamples

namespace CrossProfile
open SoraSwap
open CredentialExamples (users send fixture)
open RosterExamples (lookup detached)

def configs (field : Privacy.Bytes) : PrincipalAudit.Inputs users :=
  fun _ => ⟨⟨id,id,id⟩,fun _ => ⟨[],[],[],[],none⟩,fun _ => field⟩

-- Synthetic fixtures. The calls use profile 0, while profile 2 may be
-- enrolled as idle or may first appear after the call.
def personal := "private customer memo"
def owner := SigningKeys.encode .secret true SignedExample.sk
def other := SigningKeys.encode .secret true (fixture 86)
def allUsers : PrincipalPrivacy.Selection :=
  ⟨lookup,⟨id,id,id⟩,⟨some owner,none,[other,personal]⟩,[2],[personal]⟩
def later := {allUsers with idle := []}
def partialList := {allUsers with credentials := ⟨some owner,none,[personal]⟩}
def wrong := {allUsers with derive := fun _ => fixture 99}
def good := configs SignedExample.payload
def foreignKey := configs (17 :: (users.secret 2).val ++ [18])
def exposedText := configs (ClientEcho.utf8 ("[" ++ personal ++ "]"))
def authenticated := {allUsers with credentials :=
  {allUsers.credentials with login := some ("alice","confidential-password")}}
def joined := ClientEcho.utf8 "alice:confidential-password"
def toServer (header url : Privacy.Bytes) : PrincipalAudit.Inputs users :=
  fun i => {good i with destination := fun _ => ⟨url,[],[],[],some header⟩}
def toLoggedIn := toServer joined []
def allow := PrincipalPrivacy.accept (p := users)

def checks : List (String × Bool) := [
  ("enrolled seed in Basic", !allow {authenticated with credentials :=
    {allUsers.credentials with login := some ("alice",other)}}
      (toServer (ClientEcho.utf8 ("alice:" ++ other)) []) [send]),
  ("matching Basic input", allow authenticated toLoggedIn [send]),
  ("wrong Basic input", !allow authenticated (toServer (ClientEcho.utf8 "alice:other") []) [send]),
  ("unexpected Basic input", !allow allUsers toLoggedIn [send]),
  ("Basic in URL", !allow authenticated (toServer joined joined) [send]),
  ("Basic password in URL", !allow authenticated (toServer joined
    (ClientEcho.utf8 "confidential-password")) [send]),
  ("active and idle", allow allUsers good [send]),
  ("later signer", allow later good [send,detached 2]),
  ("local check alone", PrincipalAudit.clean foreignKey send),
  ("other profile seed", !allow allUsers foreignKey [send]),
  ("later signer seed", !allow later foreignKey [send,detached 2]),
  ("private data in one field", !allow allUsers exposedText [send]),
  ("missing idle seed", !allow partialList good [send]),
  ("missing data selection", !allow {allUsers with confidential := ["not enrolled"]} good [send]),
  ("wrong pair", !allow wrong good [send]),
  ("late password exposure", !allow allUsers good [send,.exposePassword 3]),
  ("late key exposure", !allow allUsers good [send,.exposeKey 2])]
#eval checks.filterMap fun (name, ok) => if ok then none else some name
end CrossProfile
"""


class PrincipalLimits(unittest.TestCase):
    def check_program(self, program, expected):
        result = subprocess.run(
            ["lake", "env", "lean", "-s262144", "-DwarningAsError=true", "-DautoImplicit=false",
             "--stdin"],
            cwd=FORMAL, input=program, capture_output=True, text=True,
        )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual(result.stdout.strip(), expected)

    def test_ordered_permits_and_gross_limits(self):
        build_lean_modules("SoraSwap.PrincipalAudit", "SoraSwap.PrincipalCheckpoint",
                           "SoraSwap.SharedCheckExamples")
        self.check_program(PROGRAM, "[]")

    def test_other_signers_and_private_text(self):
        build_lean_modules("SoraSwap.PrincipalSettlement", "SoraSwap.RosterExamples")
        self.check_program(CROSS_PROFILE, "[]")

    def test_sale_replay_and_remaining_ticket(self):
        build_lean_modules("SoraSwap.PrincipalReplay", "SoraSwap.SharedCheckExamples",
                           "SoraSwap.SourceIssuance")
        self.check_program(REPLAY, "")


if __name__ == "__main__":
    unittest.main()
