# SPDX-License-Identifier: Apache-2.0
"""Bind the local bridge journal to typed request and signing preparation arguments."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBridgeSigned
import SoraSwap.BrowserExample
open SoraSwap
open CodeBridgeSigned (decode prepare)
open BridgePosted (Action Route)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

deriving instance DecidableEq for Settlement.Direction
deriving instance DecidableEq for Settlement.Call
deriving instance DecidableEq for Action

def identify (raw : String) : Option Nat := do
  let id ← raw.toNat?
  if toString id = raw then some id else none
theorem canonical (raw : String) (id : Nat) (ok : identify raw = some id) : toString id = raw := by
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> cases h
  assumption
def cfg : BridgePosted.Manager 4 :=
  ⟨"bridge",false,true,1,10,7,
    ⟨fun i => i+1,fun i => i+10,fun _ => 1,fun _ => 0⟩,
    ⟨fun _ => true,fun _ => true,fun _ => false,3⟩,
    [5],identify,toString,canonical,fun _ => true⟩
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "proof",
   fun address => if address = "bridge" || address = "other" then some "bridge.sccp_bridge" else none⟩
def resolve : AssetInstruction.Resolution 4 :=
  ⟨fun s => if s = "alice" then some 0 else if s = "bob" then some 2 else
    if s = "proof" then some 3 else none,
   fun s => if s = "coin" then some 20 else none,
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
def lock := "lock_to_remote"
def finalize := "finalize_inbound"
def register := "register_bridge_asset"
def send (route id dst q : String) : AssetPayload.Fields :=
  [("route",route),("transfer",id),("recipient",dst),("amount",q)]
def receive (id dst q : String) : AssetPayload.Fields :=
  [("route","4"),("message_id",id),("recipient",dst),("amount",q)]
def listing (home digits : String) : AssetPayload.Fields :=
  [("asset_key","5"),("asset","coin"),("home_domain",home),("decimals",digits)]
def decodeCall := decode users cfg resolve
def fromPrep := prepare users cfg resolve
def fields := send "4" "40" "71" "1.25"
def bytes := body "alice" "bridge" lock fields
def outgoing : Fin 4 × Route × Action 4 := (0,Route.lock,Action.relay ⟨4,40,125*10^26,.send 0 71⟩)
"""


class BridgeSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBridgeSigned", "SoraSwap.BrowserExample")

    def test_outbound_actor_id_route_destination_and_quantity(self):
        check_bundle(MODEL + """
#guard decodeCall 0 bytes == some outgoing
#guard fromPrep 0 (prep "alice" "bridge" lock fields) == some outgoing
#guard decodeCall 0 (body "alice" "bridge" lock fields.reverse) == some outgoing
#guard (decodeCall 1 bytes).isNone
#guard (decodeCall 0 (body "proof" "bridge" lock fields)).isNone
#guard (fromPrep 0 (prep "proof" "bridge" lock fields)).isNone
#guard (decodeCall 0 (body "alice" "other" lock fields)).isNone
#guard (fromPrep 0 (prep "alice" "other" lock fields)).isNone
#guard (decodeCall 0 (body "alice" "bridge" finalize fields)).isNone
def changed := [send "5" "40" "71" "1.25",send "4" "41" "71" "1.25",
  send "4" "40" "72" "1.25",send "4" "40" "71" "1.26"]
#guard changed.all fun args =>
  let out := decodeCall 0 (body "alice" "bridge" lock args)
  out.isSome && out != some outgoing && out == fromPrep 0 (prep "alice" "bridge" lock args)
example {sender : Fin 4} {r id qty dst : Nat}
    (prepared : fromPrep 0 (prep "alice" "bridge" lock fields) = some outgoing)
    (two : decodeCall 0 bytes = some (sender,.lock,.relay ⟨r,id,qty,.send sender dst⟩)) :
    sender = 0 ∧ r = 4 ∧ id = 40 ∧ qty = 125 * 10^26 ∧ dst = 71 := by
  have one : decodeCall 0 bytes = some outgoing := by
    unfold decodeCall decode WriterBody.decode bytes body
    rw [BodyCodec.round_trip (valid _ _ _ _)]
    exact prepared
  obtain ⟨who,_,same⟩ := CodeBridgeSigned.unique two one
  cases same
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
""", ROOT / "formal")

    def test_finalization_authority_and_destination_are_distinct_inputs(self):
        check_bundle(MODEL + """
def args := receive "10" "bob" "0.0000000000000000000000000001"
def incoming : Fin 4 × Route × Action 4 := (3,Route.finalize,Action.relay ⟨4,10,1,.receive 3 2⟩)
#guard decodeCall 1 (body "proof" "bridge" finalize args) == some incoming
#guard fromPrep 1 (prep "proof" "bridge" finalize args) == some incoming
#guard (decodeCall 0 (body "proof" "bridge" finalize args)).isNone
#guard (decodeCall 1 (body "proof" "bridge" finalize (send "4" "10" "71" "1"))).isNone
#guard (decodeCall 1 (body "proof" "bridge" finalize (receive "10" "71" "1"))).isNone
#guard decodeCall 1 (body "proof" "bridge" finalize (receive "10" "alice" "1")) ==
  some (3,.finalize,.relay ⟨4,10,10^28,.receive 3 0⟩)
#guard decodeCall 1 (body "proof" "bridge" finalize (receive "11" "bob" "1")) ==
  some (3,.finalize,.relay ⟨4,11,10^28,.receive 3 2⟩)
""", ROOT / "formal")

    def test_registry_and_noncanonical_arguments(self):
        check_bundle(MODEL + """
#guard decodeCall 0 (body "alice" "bridge" register (listing "81" "28")) ==
  some (0,.register,.register 5 20 81 28)
-- Signed integer decoding preserves invalid values for the contract guards.
#guard fromPrep 0 (prep "alice" "bridge" register (listing "-1" "29")) ==
  some (0,.register,.register 5 20 (-1) 29)
#guard (decodeCall 0 (body "alice" "bridge" register (listing "081" "28"))).isNone
#guard (decodeCall 0 (body "alice" "bridge" register (listing "0" "2.5"))).isNone
#guard [fields.dropLast,fields ++ [("amount","1.25")],fields ++ [("unknown","1")],
    send "04" "40" "71" "1.25",send "4" "040" "71" "1.25",send "4" "40" "bob" "1.25",
    send "4" "40" "71" "-1",send "4" "40" "71" "1.250",
    send "4" "40" "71" "0.00000000000000000000000000001"].all fun args =>
  (decodeCall 0 (body "alice" "bridge" lock args)).isNone && (fromPrep 0 (prep "alice" "bridge" lock args)).isNone
""", ROOT / "formal")

    def test_equal_message_boundary_and_checked_row_projection(self):
        check_bundle(MODEL + """
open CanonicalRequest (Accepted signed)
example {old next : Accepted} {sha : CanonicalRequest.Bytes → CanonicalRequest.Bytes}
    (accepted : decodeCall 0 old.val.body = some outgoing)
    (same : signed sha old.val = signed sha next.val)
    (changed : decodeCall 0 next.val.body ≠ some outgoing) :
    old.val.body ≠ next.val.body ∧ sha old.val.body = sha next.val.body :=
  (CodeBridgeSigned.sameMessage (first := old) (second := next) accepted same).resolve_left changed

open MultiSigner (Step Row events journal)
variable {p : SignerTimeline.Population} {xs : List (Step p 4)}
  {d : PostedHistory.Policy 4} {start finish : BridgePosted.State 4}
  {before after : List (Row 4)} {row : Row 4} {g : CodePolicy.Loaded}
example (ok : CodeBridgeImage.Checked g)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : BridgePosted.Ready cfg start)
    (scanned : PostedHistory.scan (BridgePosted.step d cfg) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method action,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      d.resolve.account (d.users key).account = some actor ∧
      decode d.users cfg d.resolve key req.val.body = some (actor,method,action) ∧
      CodeBridgeSigned.Origins d.users cfg d.resolve xs key req actor method action ∧
      (∀ path id qty sender target, action = .relay ⟨path,id,qty,.send sender target⟩ →
        sender = actor ∧ LedgerScale.amount row.op.action = qty ∧
        ∃ nonce, finish.cash.outbound id = some ⟨path,actor,target,qty,nonce⟩) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,receipt,secure,_,_,_,input,caller,releases,_,amount,record,_⟩ :=
    CodeBridgeSigned.atRow ok directory accepted codec initial scanned split
  refine ⟨_,_,_,_,_,receipt.identified,secure.privateKey,caller,input,releases,?_⟩
  intro path id qty sender target action
  rw [action] at amount record
  exact ⟨record.1,amount,_,record.2.2.1⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
