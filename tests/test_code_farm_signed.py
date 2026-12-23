# SPDX-License-Identifier: Apache-2.0
"""Check the farm caller, signed action, timing and state-derived reward."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeFarmSigned
import SoraSwap.FarmTicketExamples
open SoraSwap
open FarmPostedExamples (manager unit)
open CodeFarmSigned (decode prepare restore)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
deriving instance DecidableEq for FarmCalls.Action
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "bob",
   fun a => if a = "farms.farm" || a = "other" then some "farms.farm" else none⟩
def resolve : AssetInstruction.Resolution 3 :=
  {FarmPostedExamples.policy.resolve with
    account := fun s => if s = "alice" then some 0 else if s = "bob" then some 2 else none}
def body (who addr method : String) (args : AssetPayload.Fields) :=
  BodyCodec.encode fun key => match key with
    | "authority" => some who
    | "contract_address" => some addr
    | "entrypoint" => some method
    | "payload" => AssetPayload.encode args
    | _ => none
def prep (who addr method : String) (args : AssetPayload.Fields) : BrowserSubmission.Preparation :=
  let target : CallBudget.Target := ⟨addr,method⟩
  {FarmTicketExamples.prep with
    raw := {BrowserExample.raw with scope := {BrowserExample.raw.scope with account := who}}
    payload := AssetPayload.encode args
    target
    stable := {BrowserExample.stable with target}}
def key (id : String) : AssetPayload.Fields := [("position",id)]
def qty (q : String) : AssetPayload.Fields := [("amount",q)]
def input (id q : String) := key id ++ qty q
def target := (manager 7).address
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users (manager 7) resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users (manager 7) resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class FarmSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmSigned", "SoraSwap.FarmTicketExamples")

    def test_exact_signed_actor_target_and_quantity(self):
        check_bundle(MODEL + """
#guard readBody "alice" "stake" (input "alpha" "2") == some (0,.stake,.stake "alpha" (2*unit))
#guard readPrep "bob" "unstake" (input "beta" "1.25").reverse ==
  some (2,.unstake,.unstake "beta" (125*10^26))
#guard readBody "alice" "fund_rewards" (qty "4") == some (0,.fund,.fundRewards (4*unit))
#guard readPrep "alice" "fund_rewards" (qty "4") == readBody "alice" "fund_rewards" (qty "4")
#guard [("alpha","1.25"),("beta","2")].all fun (id,q) =>
  let value := readBody "alice" "stake" (input id q)
  value.isSome && value != readBody "alice" "stake" (input "alpha" "2") &&
    value == readPrep "alice" "stake" (input id q)
#guard (decode users (manager 7) resolve 0 (body "bob" target "claim" (key "a"))).isNone
#guard (prepare users (manager 7) resolve 1 (prep "alice" target "claim" (key "a"))).isNone
#guard (decode users (manager 7) resolve 0 (body "alice" "other" "claim" (key "a"))).isNone
#guard (prepare users (manager 7) resolve 0 (prep "alice" "other" "claim" (key "a"))).isNone
#guard [[],qty "1",key "a",input "a" "-1",input "a" "2.0",
    input "a" "2" ++ key "b",input "a" "1" ++ qty "2"].all fun args =>
  (readBody "alice" "stake" args).isNone && (readPrep "alice" "unstake" args).isNone
#guard [[],input "a" "1",qty "1" ++ qty "2"].all fun args =>
  (readBody "alice" "fund_rewards" args).isNone
#guard (readBody "alice" "sync_slot" []).isNone
""", ROOT / "formal")

    def test_claim_has_only_position_and_host_provides_slot(self):
        check_bundle(MODEL + """
#guard readBody "bob" "claim" (key "alpha") == some (2,.claim,.claim "alpha")
#guard readPrep "alice" "claim" (key "beta") == some (0,.claim,.claim "beta")
#guard [[],qty "1",input "a" "1",key "a" ++ key "a",key "a" ++ [("recipient","bob")]].all
  fun fields => (readBody "alice" "claim" fields).isNone && (readPrep "alice" "claim" fields).isNone
open FarmPostedExamples (funded pay policy)
def request := FarmPostedExamples.claim.approval.ticket.request
#guard restore users (manager 6) resolve 0 request == some (6,0,.claim,.claim "alpha")
#guard restore users (manager 7) resolve 0 request == some (7,0,.claim,.claim "alpha")
#guard (FarmPosted.step policy (manager 6) (FarmPosted.clean funded) (PostedHistory.batch pay)).isNone
#guard (FarmPosted.step policy (manager 7) (FarmPosted.clean funded) (PostedHistory.batch pay)).isSome
example {s v : FarmCalls.Snapshot 3} {x : MultiSigner.Call 3} {a : AssetPermit.Approval 3}
    {q : Nat} {actor : Fin 3} {name : String} {op : Ledger.Op 3}
    (ready : FarmPosted.Ready (manager 7) s)
    (app : FarmPosted.Applied policy (manager 7) s x v a .claim actor (.claim name) q)
    (single : x.inv.ops = [op]) :
    a.ticket.args = key name ∧ op = ⟨10,.transfer 1 actor q⟩ ∧
    (∃ p, FarmCalls.find name s.positions = some (actor,p) ∧
      q = FarmCustody.reward (manager 7).venue
        (FarmPosted.owed (manager 7) s ((manager 7).now a.ticket) p.position)) ∧
    v.totals.distributed = s.totals.distributed + q ∧
    ∀ grant who, FarmCalls.attempt (manager 7).venue v
      ⟨(manager 7).now a.ticket,who,grant,.claim name⟩ = none :=
  CodeFarmSigned.paid app ready single
""", ROOT / "formal")

    def test_http_timestamp_nonce_and_action_are_bound(self):
        check_bundle(MODEL + """
open CanonicalRequest (Accepted Bytes signed)
example {a b : Accepted} {i j : FarmCalls.Action} {r m : FarmJournal.Method}
    {x y : Fin 3} {k : Nat}
    (one : decode users (manager 7) resolve k a.val.body = some (x,r,i))
    (two : decode users (manager 7) resolve k b.val.body = some (y,m,j))
    (sha : Bytes → Bytes) (same : signed sha a.val = signed sha b.val)
    (apart : x ≠ y ∨ r ≠ m ∨ i ≠ j) :
    a.val.timestamp = b.val.timestamp ∧ a.val.nonce = b.val.nonce ∧
      a.val.body ≠ b.val.body ∧ sha a.val.body = sha b.val.body := by
  obtain ⟨time,nonce,terms⟩ := CodeFarmSigned.message one two sha same
  refine ⟨time,nonce,terms.resolve_left ?_⟩
  rintro ⟨_,rfl,rfl,rfl⟩
  simp at apart
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
