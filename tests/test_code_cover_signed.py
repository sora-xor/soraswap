# SPDX-License-Identifier: Apache-2.0
"""Bind each of the five cover payments to its signed fields and stored terms."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeCoverSigned
import SoraSwap.CoverPostedExamples
import SoraSwap.BrowserExample
open SoraSwap
open CodeCoverSigned (decode prepare restore)
open CoverPostedExamples (manager unit terms buy claim cfg ready paid controls allow)
open CoverExecution.Projection (applyCall execute lookup)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
deriving instance DecidableEq for CoverExecution.Terms
deriving instance DecidableEq for CoverExecution.Observation
deriving instance DecidableEq for CoverExecution.Call
def target := (manager 5).address
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "bob",
   fun a => if a = target || a = "other" then some "cover.policy_manager" else none⟩
def resolve : AssetInstruction.Resolution 3 :=
  {AssetPermitExamples.resolve with
    account := fun s => if s = "bob" then some 2 else AssetPermitExamples.resolve.account s}
def body (who addr method : String) (args : AssetPayload.Fields) :=
  BodyCodec.encode fun key => match key with
    | "authority" => some who
    | "contract_address" => some addr
    | "entrypoint" => some method
    | "payload" => AssetPayload.encode args
    | _ => none
def prep (who addr method : String) (args : AssetPayload.Fields) : BrowserSubmission.Preparation :=
  let action : CallBudget.Target := ⟨addr,method⟩
  {BrowserExample.prep with
    raw := {BrowserExample.raw with scope := {BrowserExample.raw.scope with account := who}}
    payload := AssetPayload.encode args
    target := action
    stable := {BrowserExample.stable with target := action}}
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users (manager 5) resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users (manager 5) resolve (if who = "alice" then 0 else 1) (prep who target method args)
def qty (q : String) : AssetPayload.Fields := [("amount",q)]
def recipient (a : String) : AssetPayload.Fields := [("recipient",a)]
def policyId (q : String) : AssetPayload.Fields := [("policy_id",q)]
"""


class CoverSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverSigned", "SoraSwap.CoverPostedExamples",
                           "SoraSwap.BrowserExample")

    def test_actor_target_funding_and_withdrawal(self):
        check_bundle(MODEL + """
#guard readBody "bob" "fund_reserve" (qty "1.25") == some (2,.fund,.fund (125*10^26))
#guard readPrep "alice" "withdraw_surplus" (qty "2" ++ recipient "bob") ==
  some (0,.withdraw,.withdraw 2 (2*unit))
#guard readBody "alice" "withdraw_surplus" (recipient "bob" ++ qty "2") ==
  readPrep "alice" "withdraw_surplus" (qty "2" ++ recipient "bob")
#guard (decode users (manager 5) resolve 0 (body "bob" target "fund_reserve" (qty "1"))).isNone
#guard (prepare users (manager 5) resolve 1 (prep "alice" target "fund_reserve" (qty "1"))).isNone
#guard (decode users (manager 5) resolve 0 (body "alice" "other" "fund_reserve" (qty "1"))).isNone
#guard (prepare users (manager 5) resolve 0 (prep "alice" "other" "fund_reserve" (qty "1"))).isNone
#guard [[],qty "-1",qty "1.0",qty "2" ++ qty "1",qty "1" ++ recipient "bob"].all fun args =>
  (readBody "alice" "fund_reserve" args).isNone
#guard [[],qty "1",recipient "bob",recipient "stranger" ++ qty "2",
    recipient "bob" ++ qty "2" ++ recipient "vault"].all fun args =>
  (readPrep "alice" "withdraw_surplus" args).isNone
#guard (readBody "alice" "expire_policy" (policyId "1")).isNone
#guard (readBody "alice" "record_observation" []).isNone
""", ROOT / "formal")

    def test_all_eight_registration_terms(self):
        check_bundle(MODEL + """
def fields := buy.ticket.args
def purchase := readBody "alice" "register_policy" fields
#guard purchase == some (0,.buy,.buy terms)
#guard readPrep "alice" "register_policy" fields.reverse == purchase
#guard fields.length == 8 && fields.all fun (name,_) =>
  let missing := fields.filter fun (k,_) => k != name
  let changed := (name,"3") :: missing
  (readBody "alice" "register_policy" missing).isNone &&
  (readBody "alice" "register_policy" ((name,"3") :: fields)).isNone &&
  (readBody "alice" "register_policy" changed).isSome &&
  readBody "alice" "register_policy" changed != purchase &&
  readBody "alice" "register_policy" changed == readPrep "alice" "register_policy" changed
#guard [("payout_amount","-1"),("lower_bound","1.0"),("upper_bound","02"),
   ("term_slots","-1"),("breach_duration_slots","02"),("required_observations","2.1"),
   ("covered_notional","-1"),("premium_paid","1.000")].all fun (name,bad) =>
  (readBody "alice" "register_policy" ((name,bad) :: fields.filter fun (k,_) => k != name)).isNone
#guard (readBody "alice" "register_policy" (policyId "1" ++ fields)).isNone
#guard CoverPostedExamples.issue.premiums == unit && CoverPostedExamples.issue.reserved == 4*unit
""", ROOT / "formal")

    def test_claim_route_window_beneficiary_and_no_second_payment(self):
        check_bundle(MODEL + """
#guard readBody "alice" "route_claim" (policyId "1") == some (0,.claim,.claim 1 false)
#guard readPrep "bob" "push_claim" (policyId "1") == some (2,.push,.claim 1 true)
#guard ["route_claim","push_claim"].all fun method =>
  [[],policyId "-1",policyId "01",policyId "1.0",policyId "1" ++ policyId "1",
    policyId "1" ++ recipient "bob",policyId "1" ++ qty "4"].all fun args =>
    (readBody "alice" method args).isNone && (readPrep "bob" method args).isNone
def request := (claim true 0).ticket.request
#guard [7208,7209].all fun h => restore users (manager h) resolve 0 request ==
  some (h,0,.push,.claim 1 true)
#guard (execute cfg controls allow ready 2 7208 (.claim 1 true)).isNone
#guard (execute cfg controls allow ready 2 7209 (.claim 1 false)).isNone
def result := applyCall cfg controls allow ready 2 7209 (.claim 1 true)
#guard result.ledger.balance 10 0 == 4*unit && result.ledger.balance 10 2 == 0 &&
  result.reserved == 0 && result.settled == 4*unit
#guard (lookup result 1).any fun y => y.owner == 0 && y.status == 3 && y.paid == 4*unit
#guard [true,false].all fun push => (execute cfg controls allow result 0 9000 (.claim 1 push)).isNone
example {d : PostedHistory.Policy 3} {a : AssetPermit.Approval 3}
    {x : MultiSigner.Call 3} {id : Nat} {s v z : CoverExecution.State 3}
    {op : Ledger.Op 3} (app : CoverPosted.Applied d (manager 7209) s x v a .push 2 (.claim id true))
    (safe : CoverExecution.Sound cfg s) (later : CoverExecution.History cfg v z)
    (single : x.inv.ops = [op]) :
    a.ticket.args = policyId (id : Int).repr ∧ ∃ y, lookup s id = some y ∧ y.ready ≤ 9 ∧
      op = ⟨10,.transfer 1 y.owner y.terms.payout⟩ ∧
      (y.owner ≠ 2 → v.ledger.balance 10 2 = s.ledger.balance 10 2) ∧
      ∀ who slot again, execute cfg controls allow z who slot (.claim id again) = none := by
  obtain ⟨_,args,y,seen,_,_,_,window,_,eq,_,other,_,_,_,_,closed⟩ :=
    CodeCoverSigned.paid app safe later single
  have when : y.ready + 7200 ≤ 7209 := window rfl
  exact ⟨args,y,seen,by omega,eq,fun h => other h.symm (by decide),closed controls allow⟩
""", ROOT / "formal")

    def test_message_agreement_or_body_hash_collision(self):
        check_bundle(MODEL + """
open CanonicalRequest (Accepted Bytes signed)
example {a b : Accepted} {z w : CoverExecution.Terms} {k : Nat}
    (one : decode users (manager 5) resolve k a.val.body = some (0,.buy,.buy z))
    (two : decode users (manager 5) resolve k b.val.body = some (0,.buy,.buy w))
    (sha : Bytes → Bytes) (same : signed sha a.val = signed sha b.val) (apart : z ≠ w) :
    a.val.timestamp = b.val.timestamp ∧ a.val.nonce = b.val.nonce ∧
      a.val.body ≠ b.val.body ∧ sha a.val.body = sha b.val.body := by
  obtain ⟨time,nonce,terms⟩ := CodeCoverSigned.message one two sha same
  refine ⟨time,nonce,terms.resolve_left ?_⟩
  rintro ⟨_,_,_,h⟩
  exact apart (CoverExecution.Call.buy.inj h)
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
