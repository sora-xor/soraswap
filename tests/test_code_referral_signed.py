# SPDX-License-Identifier: Apache-2.0
"""Signed referral funding, member claims and the exact authorized journal positions."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeReferralSigned
import SoraSwap.BrowserExample
import SoraSwap.ReferralPostedExamples
open SoraSwap
open CodeReferralSigned (decode prepare signed)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

open ReferralPostedExamples (manager)
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "bob",
   fun address => if address = "referral.registry" || address = "other"
     then some "referral.registry" else none⟩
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
def claim (id : String) : AssetPayload.Fields := [("member",id)]
def accrue (id q : String) : AssetPayload.Fields := claim id ++ [("amount",q)]
def fields := accrue "child" "1.25"
def target := manager.address
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users manager resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users manager resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class ReferralSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeReferralSigned", "SoraSwap.BrowserExample",
                           "SoraSwap.ReferralPostedExamples")

    def test_accrual_signs_payer_member_and_amount(self):
        check_bundle(MODEL + """
def terms : CodeReferralSigned.Input 2 := signed 0 (.accrue (125*10^26) true)
#guard readBody "alice" "accrue" fields == some (0,.accrue,terms)
#guard readPrep "alice" "accrue" fields.reverse == some (0,.accrue,terms)
#guard readBody "bob" "accrue" fields == some (2,.accrue,terms)
#guard (decode users manager resolve 0 (body "bob" target "accrue" fields)).isNone
#guard (prepare users manager resolve 1 (prep "alice" target "accrue" fields)).isNone
#guard (decode users manager resolve 0 (body "alice" "other" "accrue" fields)).isNone
#guard (prepare users manager resolve 0 (prep "alice" "other" "accrue" fields)).isNone
#guard [accrue "parent" "1.25",accrue "child" "1.26"].all fun args =>
  let v := readBody "alice" "accrue" args
  v.isSome && v != some (0,.accrue,terms) && v == readPrep "alice" "accrue" args
#guard [accrue "other" "1.25",accrue "child" "1.250",accrue "child" "-1",claim "child",
  fields ++ [("member","parent")],fields ++ [("amount","4")],fields ++ [("payer","bob")]].all
  fun args => (readBody "alice" "accrue" args).isNone && (readPrep "alice" "accrue" args).isNone
""", ROOT / "formal")

    def test_claim_signs_member_but_cannot_choose_amount_or_recipient(self):
        check_bundle(MODEL + """
#guard readBody "alice" "claim" (claim "child") == some (0,.claim,signed 0 .claim)
#guard readPrep "bob" "claim" (claim "parent") == some (2,.claim,signed 1 .claim)
#guard (decode users manager resolve 0 (body "bob" target "claim" (claim "child"))).isNone
#guard [[],claim "unknown",claim "child" ++ claim "child",fields,
  claim "child" ++ [("owner","alice")],claim "child" ++ [("recipient","bob")]].all fun args =>
  (readBody "alice" "claim" args).isNone && (readPrep "alice" "claim" args).isNone
#guard (readBody "alice" "bind" (claim "child")).isNone
""", ROOT / "formal")

    def test_same_browser_request_fixes_all_successful_arguments(self):
        check_bundle(MODEL + """
open CodeReferralSigned (Paid)
example {t u : AssetIntent.Ticket} {s v a b : ReferralExecution.Registry 3 2}
    {payer who : Fin 3} {id j : Fin 2} {method r : ReferralPosted.Route}
    {i other : ReferralExecution.Call 2} {ops ops' : List (Ledger.Op 3)}
    {k : Nat} {bytes : CanonicalRequest.Bytes}
    (one : decode users manager resolve k bytes = some (payer,method,signed id i))
    (two : decode users manager resolve k bytes = some (who,r,signed j other))
    (first : Paid manager t s v payer id ops method i)
    (second : Paid manager u a b who j ops' r other) :
    payer = who ∧ method = r ∧ i = other ∧ id = j :=
  CodeReferralSigned.unique one two first second
""", ROOT / "formal")

    def test_each_approved_row_binds_key_actor_and_transfer(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
variable {p : SignerTimeline.Population} {xs : List (Step p 3)}
  {d : PostedHistory.Policy 3} {start finish : ReferralExecution.Registry 3 2}
  {before after : List (Row 3)} {row : Row 3}
example (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : ReferralPosted.Ready manager start)
    (scanned : PostedHistory.scan (ReferralPosted.step d manager) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method id i s,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      decode d.users manager d.resolve key req.val.body = some (actor,method,signed id i) ∧
      d.resolve.account (d.users key).account = some actor ∧
      ReferralExecution.History manager.config start s ∧
      (match method,i with
      | .accrue,.accrue q found => found ∧ row.op = ⟨10,.transfer actor 1 q⟩
      | .claim,.claim => (s.book id).owner = some actor ∧
          row.op = ⟨10,.transfer 1 actor (s.book id).pending⟩
      | _,_ => False) := by
  obtain ⟨_,_,_,_,_,_,_,_,s,v,method,actor,id,i,receipt,secure,_,_,entry,_,_,_,read,who,_,_,paid⟩ :=
    CodeReferralSigned.atRow directory accepted codec initial scanned split
  refine ⟨_,_,actor,method,id,i,s,receipt.identified,secure.privateKey,read,who,entry.1,?_⟩
  cases method <;> cases i <;> try contradiction
  · obtain ⟨_,_,found,_,_,_,ops,_⟩ := paid
    exact ⟨found,(List.cons.inj ops).1⟩
  · obtain ⟨_,owner,_,_,ops,_⟩ := paid
    exact ⟨owner,(List.cons.inj ops).1⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
