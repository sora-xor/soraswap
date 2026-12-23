# SPDX-License-Identifier: Apache-2.0
"""Signed intents, solver deliveries, cancellations and complete journal batches."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeIntentSigned
import SoraSwap.BrowserExample
open SoraSwap
open CodeIntentSigned (decode prepare signed)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

deriving instance DecidableEq for EscrowExecution.Call

def identify (raw : String) : Option Nat := do
  let id ← raw.toNat?
  if toString id = raw then some id else none
theorem canonical (raw : String) (id : Nat) (ok : identify raw = some id) : toString id = raw := by
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> cases h
  assumption
def cfg : EscrowPosted.Manager 4 :=
  ⟨.router,"router",⟨1,3,fun _ => 1,fun _ => by decide⟩,identify,toString,canonical,
    fun _ => 17,fun _ => some ("4",7),fun _ => true⟩
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "keeper",
   fun address => if address = "router" || address = "other" then some "intents.settlement_router" else none⟩
def resolve : AssetInstruction.Resolution 4 :=
  ⟨fun s => if s = "alice" then some 0 else if s = "bob" then some 2 else
    if s = "keeper" then some 3 else none,
   fun s => if s = "coin" then some 20 else if s = "output" then some 21 else none,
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
def fields : AssetPayload.Fields :=
  [("intent_id","4"),("input_asset","coin"),("output_asset","output"),("amount_in","1.25"),
   ("min_out","2"),("solver_fee_bps","3333"),("deadline_slot","20"),("nonce","7")]
def changed (name value : String) := fields.map fun (key,text) =>
  (key,if key = name then value else text)
def fill (id q : String) : AssetPayload.Fields := [("intent_id",id),("amount_out",q)]
def target := "router"
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users cfg resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users cfg resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class IntentSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentSigned", "SoraSwap.BrowserExample")

    def test_deposit_identity_and_signed_fields(self):
        check_bundle(MODEL + """
def terms : CodeIntentSigned.Input 4 := signed 4 (.openIntent 20 21 (125*10^26) (2*10^28) 3333 20 7)
#guard readBody "alice" "open_intent" fields == some (0,.openIntent,terms)
#guard readPrep "alice" "open_intent" fields.reverse == some (0,.openIntent,terms)
#guard (decode users cfg resolve 0 (body "keeper" target "open_intent" fields)).isNone
#guard (prepare users cfg resolve 1 (prep "alice" target "open_intent" fields)).isNone
#guard (decode users cfg resolve 0 (body "alice" "other" "open_intent" fields)).isNone
#guard (prepare users cfg resolve 0 (prep "alice" "other" "open_intent" fields)).isNone
#guard (decode users {cfg with venue := .escrow} resolve 0
  (body "alice" target "open_intent" fields)).isNone
#guard [changed "intent_id" "5",changed "input_asset" "output",changed "output_asset" "coin",
  changed "amount_in" "1.26",changed "min_out" "3",changed "solver_fee_bps" "3334",
  changed "deadline_slot" "19",changed "nonce" "8"].all fun args =>
  let v := readBody "alice" "open_intent" args
  v.isSome && v != some (0,.openIntent,terms) && v == readPrep "alice" "open_intent" args
""", ROOT / "formal")

    def test_reject_noncanonical_or_ambiguous_fields(self):
        check_bundle(MODEL + """
#guard [changed "intent_id" "04",changed "input_asset" "missing",changed "output_asset" "unknown",
  changed "amount_in" "1.250",changed "min_out" "02",changed "solver_fee_bps" "03",
  changed "deadline_slot" "020",changed "nonce" "07",fields.dropLast,
  fields ++ [("nonce","8")],fields ++ [("owner","alice")]].all fun args =>
    (readBody "alice" "open_intent" args).isNone &&
    (readPrep "alice" "open_intent" args).isNone
""", ROOT / "formal")

    def test_fill_and_cancel(self):
        check_bundle(MODEL + """
def terms : CodeIntentSigned.Input 4 := signed 4 (.fill (25*10^27))
#guard readBody "keeper" "fill_intent" (fill "4" "2.5") == some (3,.fill,terms)
#guard readPrep "keeper" "fill_intent" (fill "4" "2.5").reverse == some (3,.fill,terms)
#guard readBody "keeper" "fill_intent" (fill "4" "2.6") != some (3,.fill,terms)
#guard readPrep "keeper" "fill_intent" (fill "5" "2.5") != some (3,.fill,terms)
def idArgs : AssetPayload.Fields := [("intent_id","4")]
#guard readBody "alice" "cancel_intent" idArgs == some (0,.cancelIntent,signed 4 .cancel)
#guard readPrep "alice" "cancel_intent" idArgs == some (0,.cancelIntent,signed 4 .cancel)
#guard (readBody "keeper" "fill_intent" idArgs).isNone
#guard (readPrep "keeper" "cancel_intent" (fill "4" "2")).isNone
#guard (readBody "keeper" "fill_intent" (fill "04" "2")).isNone
#guard (readPrep "keeper" "fill_intent" (fill "4" "2.50")).isNone
#guard (readBody "keeper" "native_by_call_settle" []).isNone
""", ROOT / "formal")

    def test_each_row_belongs_to_the_signed_batch_and_matches_maker_terms(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
open CodeIntentSigned (Paid)
variable {p : SignerTimeline.Population} {xs : List (Step p 4)}
  {d : PostedHistory.Policy 4} {start finish : EscrowPosted.State 4}
  {before after : List (Row 4)} {row : Row 4}
example (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : EscrowPosted.Ready cfg start)
    (scanned : PostedHistory.scan (EscrowPosted.step d cfg) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method id i ops,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      decode d.users cfg d.resolve key req.val.body = some (actor,method,signed id i) ∧
      row.op ∈ ops ∧
      (∀ maker coin output q minimum bps expiry nonce first last openTicket offer fund amount,
        i = .fill amount →
        Paid cfg openTicket first last maker id offer fund
          (.openIntent coin output q minimum bps expiry nonce) →
        EscrowTerms.offer finish id = some offer →
        let cost := Pricing.down (q * bps.toNat) 10000 (cfg.config.tick coin)
        minimum ≤ amount ∧ 17 ≤ expiry ∧
        ops = EscrowJournal.leg output actor maker (if actor = maker then 0 else amount) ++
          EscrowJournal.leg coin cfg.config.custody actor (q - cost) ++
          EscrowJournal.leg coin cfg.config.custody cfg.config.fees cost) := by
  obtain ⟨_,call,_,_,_,_,_,_,approval,_,_,_,_,_,_,_,_,receipt,secure,_,_,_,_,_,_,input,_,_,_,
    o,stored,_,paid⟩ :=
    CodeIntentSigned.atRow (c := cfg) rfl directory accepted codec initial scanned split
  refine ⟨_,_,_,_,_,_,call.inv.ops,receipt.identified,secure.privateKey,input,
    by simp [receipt.inside],?_⟩
  intro maker coin output q minimum bps expiry nonce first last ticket offer fund amount h dep kept
  rw [h] at paid
  obtain ⟨price,live,_,_,sent⟩ := (CodeIntentSigned.counterparty dep kept paid stored trivial).2
  exact ⟨price,live,sent⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
