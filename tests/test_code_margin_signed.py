# SPDX-License-Identifier: Apache-2.0
"""Check signed market and account names, payer identities, amounts and posted withdrawals."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeMarginSigned
import SoraSwap.BrowserExample
import SoraSwap.MarginPostedExamples
open SoraSwap
open CodeMarginSigned (decode prepare signed)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open MarginPostedExamples (manager)
deriving instance DecidableEq for MarginExecution.Call
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "bob",
   fun address => if address = "margin.portfolio_margin" || address = "other"
     then some "margin.portfolio_margin" else none⟩
def resolve : AssetInstruction.Resolution 3 :=
  ⟨fun s => if s = "alice" then some 0 else if s = "bob" then some 2 else none,
   fun _ => none,
   ⟨fun _ _ => none,fun _ _ => none,fun _ _ => none,fun _ => none,
    fun _ _ _ => none,fun _ _ _ _ => none,fun _ => 28,fun _ _ _ _ _ => none⟩⟩

def envelope (who address method : String) (args : AssetPayload.Fields) : Submission.Fields :=
  fun key => match key with
    | "authority" => some who
    | "contract_address" => some address
    | "entrypoint" => some method
    | "payload" => AssetPayload.encode args
    | _ => none
def body (who address method : String) (args : AssetPayload.Fields) :=
  BodyCodec.encode (envelope who address method args)
theorem valid (who address method : String) (args : AssetPayload.Fields) :
    BodyCodec.Valid (envelope who address method args) := by
  intro key s emitted
  unfold envelope at emitted
  split at emitted
  · exact ⟨by decide +kernel,fun h => by cases h⟩
  · exact ⟨by decide +kernel,fun h => by cases h⟩
  · exact ⟨by decide +kernel,fun h => by cases h⟩
  · exact ⟨by decide +kernel,fun _ => AssetPayload.framed emitted⟩
  contradiction
def prep (who address method : String) (args : AssetPayload.Fields) : BrowserSubmission.Preparation :=
  let target : CallBudget.Target := ⟨address,method⟩
  {BrowserExample.prep with
    raw := {BrowserExample.raw with scope := {BrowserExample.raw.scope with account := who}}
    payload := AssetPayload.encode args
    target
    stable := {BrowserExample.stable with target}}
def key (id : String) : AssetPayload.Fields := [("account_key",id)]
def withdraw (id q : String) : AssetPayload.Fields := key id ++ [("amount",q)]
def deposit (id q : String) : AssetPayload.Fields := withdraw id q ++ [("market_id","main")]
def fields := deposit "free" "1.25"
def target := manager.address
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users manager resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users manager resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class MarginSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeMarginSigned", "SoraSwap.BrowserExample",
                           "SoraSwap.MarginPostedExamples")

    def test_deposits_sign_market_account_and_amount(self):
        check_bundle(MODEL + """
def terms : CodeMarginSigned.Input 3 := signed 0 (.deposit (125*10^26))
#guard readBody "alice" "deposit_collateral" fields == some (0,.deposit,terms)
#guard readPrep "alice" "deposit_collateral" fields.reverse == some (0,.deposit,terms)
#guard readBody "bob" "deposit_collateral" fields == some (2,.deposit,terms)
#guard (decode users manager resolve 0 (body "bob" target "deposit_collateral" fields)).isNone
#guard (prepare users manager resolve 1 (prep "alice" target "deposit_collateral" fields)).isNone
#guard (decode users manager resolve 0 (body "alice" "other" "deposit_collateral" fields)).isNone
#guard (prepare users manager resolve 0 (prep "alice" "other" "deposit_collateral" fields)).isNone
#guard [deposit "risk" "1.25",deposit "free" "1.26"].all fun args =>
  let v := readBody "alice" "deposit_collateral" args
  v.isSome && v != some (0,.deposit,terms) && v == readPrep "alice" "deposit_collateral" args
#guard [deposit "other" "1.25",deposit "free" "1.250",deposit "free" "-1",key "free",
  withdraw "free" "1",withdraw "free" "1" ++ [("market_id","other")],
  fields ++ [("account_key","risk")],fields ++ [("amount","4")],fields ++ [("payer","bob")]].all
  fun args => (readBody "alice" "deposit_collateral" args).isNone &&
    (readPrep "alice" "deposit_collateral" args).isNone
""", ROOT / "formal")

    def test_seizure_is_derived_and_withdrawal_signs_amount(self):
        check_bundle(MODEL + """
#guard readBody "bob" "liquidate_account" (key "risk") == some (2,.liquidate,signed 1 .liquidate)
#guard readPrep "alice" "liquidate_account" (key "empty") == some (0,.liquidate,signed 2 .liquidate)
#guard readBody "bob" "withdraw_collateral" (withdraw "free" "2") ==
  some (2,.withdraw,signed 0 (.withdraw (2*10^28)))
#guard readPrep "alice" "withdraw_collateral" (withdraw "risk" "1.05") ==
  some (0,.withdraw,signed 1 (.withdraw (105*10^26)))
#guard [[],key "other",fields,key "free" ++ key "risk",withdraw "free" "2",
    key "risk" ++ [("recipient","bob")]].all fun args =>
    (readBody "alice" "liquidate_account" args).isNone && (readPrep "alice" "liquidate_account" args).isNone
#guard [[],key "free",fields,withdraw "risk" "2" ++ [("recipient","bob")]].all fun args =>
  (readBody "bob" "withdraw_collateral" args).isNone && (readPrep "alice" "withdraw_collateral" args).isNone
#guard (decode users {manager with other := fun s => s == "risk"} resolve 0
  (body "alice" target "liquidate_account" (key "risk"))).isNone
#guard (readBody "alice" "approve_exposure" fields).isNone
#guard (readBody "alice" "register_market" fields).isNone
""", ROOT / "formal")

    def test_same_browser_request_fixes_all_signed_arguments(self):
        check_bundle(MODEL + """
example {payer who : Fin 3} {id j : Fin 3} {method r : MarginPosted.Route}
    {i other : MarginExecution.Call} {k : Nat} {bytes : CanonicalRequest.Bytes}
    (one : decode users manager resolve k bytes = some (payer,method,signed id i))
    (two : decode users manager resolve k bytes = some (who,r,signed j other)) :
    payer = who ∧ method = r ∧ id = j ∧ i = other :=
  CodeMarginSigned.unique one two
""", ROOT / "formal")

    def test_each_approved_row_binds_key_actor_and_transfer(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {start finish : MarginPosted.State 3 3}
  {before after : List (Row 3)} {row : Row 3}
example (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : MarginPosted.Ready manager start)
    (scanned : PostedHistory.scan (MarginPosted.step d manager) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method id i s,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id i) ∧
      d.resolve.account (d.users key).account = some actor ∧
      MarginPosted.Ready manager s ∧
      (match method,i with
      | .deposit,.deposit q =>
          row.op = ⟨manager.config.asset,.transfer actor manager.config.vault q⟩
      | .liquidate,.liquidate => ∃ y, s.account id = some y ∧ y.healthBps < manager.config.threshold ∧
          row.op = ⟨manager.config.asset,.transfer manager.config.vault manager.config.controller y.collateral⟩
      | .withdraw,.withdraw q => ∃ y, s.account id = some y ∧ y.owner = actor ∧
          row.op = ⟨manager.config.asset,.transfer manager.config.vault actor q⟩
      | _,_ => False) := by
  obtain ⟨_,_,_,_,_,_,_,_,s,v,method,actor,id,i,_,receipt,secure,_,_,entry,_,_,_,read,who,_,_,paid⟩ :=
    CodeMarginSigned.atRow directory accepted codec initial scanned split
  refine ⟨_,_,actor,method,id,i,s,receipt.identified,secure.privateKey,read,who,entry.ready,?_⟩
  cases method <;> cases i <;> try contradiction
  · exact (List.cons.inj paid.2.2.2.2.2).1
  · obtain ⟨y,seen,bad,_,_,_,_,ops,_⟩ := paid
    exact ⟨y,seen,bad,(List.cons.inj ops).1⟩
  · obtain ⟨y,seen,owner,_,_,_,_,_,ops⟩ := paid
    exact ⟨y,seen,owner,(List.cons.inj ops).1⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
