# SPDX-License-Identifier: Apache-2.0
"""Signed escrow terms, event boundary, and exact journal payments."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeEscrowSigned
import SoraSwap.BrowserExample
open SoraSwap
open CodeEscrowSigned (decode prepare)
open EscrowPosted (Route)
open CodeEscrowSigned (bindEvent signed)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

deriving instance DecidableEq for EscrowExecution.Call
deriving instance DecidableEq for CodeEscrowSigned.Input

def identify (raw : String) : Option Nat := do
  let id ← raw.toNat?
  if toString id = raw then some id else none
theorem canonical (raw : String) (id : Nat) (ok : identify raw = some id) : toString id = raw := by
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp ok
  split at h <;> cases h
  assumption
def cfg : EscrowPosted.Manager 4 :=
  ⟨.escrow,"escrow",⟨1,3,fun _ => 1,fun _ => by decide⟩,identify,toString,canonical,
    fun _ => 17,fun _ => some ("4",7),fun _ => true⟩
def users : MultiSigner.Directory := fun k =>
  ⟨if k = 0 then "alice" else "keeper",
   fun address => if address = "escrow" || address = "other" then some "escrow.conditional_escrow" else none⟩
def resolve : AssetInstruction.Resolution 4 :=
  ⟨fun s => if s = "alice" then some 0 else if s = "bob" then some 2 else
    if s = "keeper" then some 3 else none,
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
def opening (id who asset amount expiry code : String) : AssetPayload.Fields :=
  [("escrow_id",id),("taker",who),("asset",asset),("amount",amount),
   ("expiry_slot",expiry),("condition_code",code)]
def fields := opening "4" "bob" "coin" "1.25" "20" "7"
def accept (id code : String) : AssetPayload.Fields := [("escrow_id",id),("condition_code",code)]
def target := "escrow"
def trigger := "native_by_call_settle"
def readBody (who method : String) (args : AssetPayload.Fields) :=
  decode users cfg resolve (if who = "alice" then 0 else 1) (body who target method args)
def readPrep (who method : String) (args : AssetPayload.Fields) :=
  prepare users cfg resolve (if who = "alice" then 0 else 1) (prep who target method args)
"""


class EscrowSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowSigned", "SoraSwap.BrowserExample")

    def test_deposit_identity_and_signed_fields(self):
        check_bundle(MODEL + """
def terms := signed 4 (EscrowExecution.Call.openEscrow (2 : Fin 4) 20 (125*10^26) 20 7)
#guard readBody "alice" "open_escrow" fields == some (0,.openEscrow,terms)
#guard readPrep "alice" "open_escrow" fields.reverse == some (0,.openEscrow,terms)
#guard (decode users cfg resolve 0 (body "keeper" target "open_escrow" fields)).isNone
#guard (prepare users cfg resolve 1 (prep "alice" target "open_escrow" fields)).isNone
#guard (decode users cfg resolve 0 (body "alice" "other" "open_escrow" fields)).isNone
#guard (prepare users cfg resolve 0 (prep "alice" "other" "open_escrow" fields)).isNone
#guard (decode users {cfg with venue := .router} resolve 0
  (body "alice" target "open_escrow" fields)).isNone
#guard [opening "5" "bob" "coin" "1.25" "20" "7",opening "4" "keeper" "coin" "1.25" "20" "7",
  opening "4" "bob" "coin" "1.26" "20" "7",opening "4" "bob" "coin" "1.25" "19" "7",
  opening "4" "bob" "coin" "1.25" "20" "8"].all fun args =>
  let v := readBody "alice" "open_escrow" args
  v.isSome && v != some (0,.openEscrow,terms) && v == readPrep "alice" "open_escrow" args
#guard [opening "04" "bob" "coin" "1.25" "20" "7",opening "4" "bob" "other" "1.25" "20" "7",
  opening "4" "bob" "coin" "1.250" "20" "7",fields.dropLast,fields ++ [("taker","keeper")]].all
  fun args => (readBody "alice" "open_escrow" args).isNone &&
    (readPrep "alice" "open_escrow" args).isNone
""", ROOT / "formal")

    def test_direct_accept_cancel_and_refund(self):
        check_bundle(MODEL + """
#guard readBody "alice" "accept_escrow" (accept "4" "7") == some (0,.accept,.direct 4 (.accept 7))
#guard readPrep "keeper" "accept_escrow" (accept "9" "-1") == some (3,.accept,.direct 9 (.accept (-1)))
#guard (readBody "alice" "accept_escrow" (accept "4" "07")).isNone
def idArgs : AssetPayload.Fields := [("escrow_id","4")]
#guard readBody "alice" "cancel_escrow" idArgs == some (0,.cancelEscrow,.direct 4 .cancel)
#guard readPrep "keeper" "refund_expired" idArgs == some (3,.refund,.direct 4 .refund)
#guard (readBody "keeper" "refund_expired" (accept "4" "7")).isNone
#guard bindEvent cfg (some ("8",9)) (.direct 4 (.accept 7)) == some (4,.accept 7,none)
""", ROOT / "formal")

    def test_trigger_requires_independent_host_input(self):
        check_bundle(MODEL + """
#guard readBody "keeper" trigger [] == some (3,.trigger,.event)
#guard readPrep "keeper" trigger [] == some (3,.trigger,.event)
#guard [accept "4" "7",[("escrow_id","4")],[("condition_code","7")]].all fun args =>
  (readBody "keeper" trigger args).isNone && (readPrep "keeper" trigger args).isNone
#guard (bindEvent cfg none .event).isNone
#guard (bindEvent cfg (some ("04",7)) .event).isNone
#guard bindEvent cfg (some ("4",7)) .event == some (4,.trigger,some 7)
#guard bindEvent cfg (some ("9",8)) .event == some (9,.trigger,some 8)
example {id other : Nat} {code k : Int} {payload : Option (String × Int)}
    (a : bindEvent cfg payload .event = some (id,.trigger,some code))
    (b : bindEvent cfg payload .event = some (other,.trigger,some k)) :
    id = other ∧ code = k := by
  have eq := Prod.mk.inj (Option.some.inj (a.symm.trans b))
  exact ⟨eq.1,Option.some.inj (Prod.mk.inj eq.2).2⟩
""", ROOT / "formal")

    def test_trigger_checked_row_and_prior_signed_taker(self):
        check_bundle(MODEL + """
open MultiSigner (Step Row events journal)
open CodeEscrowSigned (Paid)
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
    ∃ key req actor method id i ticket,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      decode d.users cfg d.resolve key req.val.body = some (actor,method,signed id i) ∧
      (∀ maker who coin q expiry code first last openTicket offer fund, i = .trigger →
        Paid cfg openTicket first last maker id offer fund (.openEscrow who coin q expiry code) →
        EscrowTerms.offer finish id = some offer →
        cfg.event ticket = some (cfg.name id,code) ∧
        row.op = ⟨coin,.transfer cfg.config.custody who q⟩) := by
  obtain ⟨_,_,_,_,_,_,approval,_,_,_,_,_,_,_,_,receipt,secure,_,_,_,_,_,_,input,_,_,_,
    o,stored,_,paid⟩ :=
    CodeEscrowSigned.atRow (c := cfg) rfl directory accepted codec initial scanned split
  refine ⟨_,_,_,_,_,_,approval.ticket,receipt.identified,secure.privateKey,input,?_⟩
  intro maker who coin q expiry code first last ticket offer fund h deposited kept
  rw [h] at paid
  exact (CodeEscrowSigned.counterparty deposited kept paid stored trivial).2
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
