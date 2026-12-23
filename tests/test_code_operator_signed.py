# SPDX-License-Identifier: Apache-2.0
"""Check signed service names, payer identities, amounts and posted withdrawals."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeOperatorSigned
import SoraSwap.BrowserExample
import SoraSwap.OperatorPostedExamples
open SoraSwap
open CodeOperatorSigned (decode prepare signed)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open OperatorPostedExamples (manager)
deriving instance DecidableEq for OperatorExecution.Task
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "bob",
   fun address => if address = "operators.registry" || address = "other"
     then some "operators.registry" else none⟩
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
def claim (id : String) : AssetPayload.Fields := [("service",id)]
def accrue (id q : String) : AssetPayload.Fields := claim id ++ [("amount",q)]
def fields := accrue "relay" "1.25"
def target := manager.address
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users manager resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users manager resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class OperatorSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeOperatorSigned", "SoraSwap.BrowserExample",
                           "SoraSwap.OperatorPostedExamples")

    def test_deposits_sign_payer_service_and_amount(self):
        check_bundle(MODEL + """
def terms : CodeOperatorSigned.Input 2 := signed 0 (.accrue (125*10^26))
#guard readBody "alice" "bond" fields == some (0,.bond,signed 0 (.bond (125*10^26)))
#guard readPrep "bob" "bond" fields.reverse == some (2,.bond,signed 0 (.bond (125*10^26)))
#guard readBody "alice" "accrue_fees" fields == some (0,.accrue,terms)
#guard readPrep "alice" "accrue_fees" fields.reverse == some (0,.accrue,terms)
#guard readBody "bob" "accrue_fees" fields == some (2,.accrue,terms)
#guard (decode users manager resolve 0 (body "bob" target "accrue_fees" fields)).isNone
#guard (prepare users manager resolve 1 (prep "alice" target "accrue_fees" fields)).isNone
#guard (decode users manager resolve 0 (body "alice" "other" "accrue_fees" fields)).isNone
#guard (prepare users manager resolve 0 (prep "alice" "other" "accrue_fees" fields)).isNone
#guard [accrue "reserve" "1.25",accrue "relay" "1.26"].all fun args =>
  let v := readBody "alice" "accrue_fees" args
  v.isSome && v != some (0,.accrue,terms) && v == readPrep "alice" "accrue_fees" args
#guard [accrue "other" "1.25",accrue "relay" "1.250",accrue "relay" "-1",claim "relay",
  fields ++ [("service","reserve")],fields ++ [("amount","4")],fields ++ [("payer","bob")]].all
  fun args => (readBody "alice" "accrue_fees" args).isNone && (readPrep "alice" "accrue_fees" args).isNone
""", ROOT / "formal")

    def test_release_amount_and_recipient_come_from_the_book(self):
        check_bundle(MODEL + """
#guard readBody "alice" "claim_fees" (claim "relay") == some (0,.claim,signed 0 .claim)
#guard readPrep "bob" "claim_fees" (claim "reserve") == some (2,.claim,signed 1 .claim)
#guard readBody "bob" "withdraw_bond" (claim "relay") == some (2,.withdraw,signed 0 .withdraw)
#guard readPrep "bob" "withdraw_bond" (claim "reserve") == some (2,.withdraw,signed 1 .withdraw)
#guard ["claim_fees","withdraw_bond"].all fun method =>
  [[],claim "other",fields,claim "relay" ++ claim "reserve",
     claim "relay" ++ [("recipient","bob")]].all fun args =>
     (readBody "alice" method args).isNone && (readPrep "alice" method args).isNone
#guard (readBody "alice" "request_unbond" fields).isNone
#guard (readBody "alice" "register_operator" (claim "relay")).isNone
""", ROOT / "formal")

    def test_same_browser_request_fixes_all_signed_arguments(self):
        check_bundle(MODEL + """
example {payer who : Fin 3} {id j : Fin 2} {method r : OperatorPosted.Route}
    {i other : OperatorExecution.Task} {k : Nat} {bytes : CanonicalRequest.Bytes}
    (one : decode users manager resolve k bytes = some (payer,method,signed id i))
    (two : decode users manager resolve k bytes = some (who,r,signed j other)) :
    payer = who ∧ method = r ∧ id = j ∧ i = other :=
  CodeOperatorSigned.unique one two
""", ROOT / "formal")

    def test_each_approved_row_binds_key_actor_and_transfer(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {start finish : OperatorPosted.State 3 2}
  {before after : List (Row 3)} {row : Row 3}
example (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : OperatorPosted.Ready manager start)
    (scanned : PostedHistory.scan (OperatorPosted.step d manager) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method id i s,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id i) ∧
      d.resolve.account (d.users key).account = some actor ∧
      OperatorPosted.Ready manager s ∧
      (match method,i with
      | .accrue,.accrue q => ∃ y, s.book.book id = some y ∧
          row.op = ⟨y.terms.fee,.transfer actor y.terms.feeVault q⟩
      | .bond,.bond q => ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧
          row.op = ⟨y.terms.bond,.transfer actor y.terms.bondVault q⟩
      | .claim,.claim => ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧
          y.funds.jailed = false ∧ row.op = ⟨y.terms.fee,.transfer y.terms.feeVault actor y.funds.fees⟩
      | .withdraw,.withdraw => ∃ y, s.book.book id = some y ∧ actor = y.terms.owner ∧
          row.op = ⟨y.terms.bond,.transfer y.terms.bondVault actor y.funds.pending⟩
      | _,_ => False) := by
  obtain ⟨_,_,_,_,_,_,_,_,s,v,method,actor,id,i,_,receipt,secure,_,_,entry,_,_,_,read,who,_,_,paid⟩ :=
    CodeOperatorSigned.atRow directory accepted codec initial scanned split
  refine ⟨_,_,actor,method,id,i,s,receipt.identified,secure.privateKey,read,who,entry.ready,?_⟩
  cases method <;> cases i <;> try contradiction
  · obtain ⟨y,seen,_,_,_,ops,_⟩ := paid
    exact ⟨y,seen,(List.cons.inj ops).1⟩
  · obtain ⟨y,seen,owner,_,_,_,ops,_⟩ := paid
    exact ⟨y,seen,owner,(List.cons.inj ops).1⟩
  · obtain ⟨y,seen,owner,jail,_,_,_,_,_,ops⟩ := paid
    exact ⟨y,seen,owner,jail,(List.cons.inj ops).1⟩
  · obtain ⟨y,seen,owner,_,_,_,_,_,ops⟩ := paid
    exact ⟨y,seen,owner,(List.cons.inj ops).1⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
