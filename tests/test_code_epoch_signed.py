# SPDX-License-Identifier: Apache-2.0
"""Signed order arguments, scaled deposits, cancellation and settlement rows."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeEpochSigned
import SoraSwap.AuctionPostedExamples
import SoraSwap.BrowserExample
open SoraSwap
open CodeEpochSigned (decode prepare restore lines Located Line)
open AuctionPostedExamples (active manager unit first second start fund funded pay paid policy
  opened refund cancelled archive)
open AssetPermitExamples (users resolve)
open AuctionPosted (Action Route)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
deriving instance DecidableEq for AuctionPosted.Action
def req (who target method : String) (args : AssetPayload.Fields) :=
  BodyCodec.encode fun key => match key with
    | "authority" => some who
    | "contract_address" => some target
    | "entrypoint" => some method
    | "payload" => AssetPayload.encode args
    | _ => none
def prep (who target method : String) (args : AssetPayload.Fields) : BrowserSubmission.Preparation :=
  let action : CallBudget.Target := ⟨target,method⟩
  {BrowserExample.prep with
    raw := {BrowserExample.raw with scope := {BrowserExample.raw.scope with account := who}}
    payload := AssetPayload.encode args
    target := action
    stable := {BrowserExample.stable with target := action}}
def run (c : AuctionPosted.Manager 3) (method : String) (args : AssetPayload.Fields) :=
  decode users c resolve 0 (req "alice" c.address method args)
def draft (c : AuctionPosted.Manager 3) (method : String) (args : AssetPayload.Fields) :=
  prepare users c resolve 0 (prep "alice" c.address method args)
def submit := "submit_order"
def cancel := "cancel_order"
def settle := "settle_order"
def bid := [("order_id","bid")]
def order (name side quantity tick : String) :=
  [("order_id",name),("side",side),("amount",quantity),("limit_tick",tick)]
def args := order "bid" "1" "2" "1000000"
"""


class EpochSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEpochSigned", "SoraSwap.AuctionPostedExamples",
                           "SoraSwap.BrowserExample")

    def test_exact_signed_submission(self):
        check_bundle(MODEL + """
#guard run active submit args == some (0,.submit,8,.submit 1 (2*unit) 1000000)
#guard draft active submit args.reverse == run active submit args
#guard run active submit (order "ask" "2" "1.75" "7") ==
  some (0,.submit,9,.submit 2 (175*10^26) 7)
#guard restore users active resolve 0 AuctionPostedExamples.bid.approval.ticket.request ==
  some (1,0,.submit,8,.submit 1 (2*unit) 1000000)
#guard [[],bid,args ++ bid,args.tail,args ++ [("epoch","7")],order "alien" "1" "2" "1",
  order "bid" "01" "2" "1",order "bid" "-1" "2" "1",order "bid" "1" "2.00" "1",
  order "bid" "1" "2" "-3"].all fun bad =>
    (run active submit bad).isNone && (draft active submit bad).isNone
#guard (decode users active resolve 0 (req "bob" active.address submit args)).isNone
#guard (prepare users active resolve 0 (prep "bob" active.address submit args)).isNone
#guard (run manager submit args).isNone
#guard (run active settle bid).isNone
#guard (run {active with address := "other"} submit args).isNone
-- Canonical parsing alone does not imply payment admission.
#guard (run active submit (order "bid" "3" "0" "0")).isSome
#guard (AuctionPosted.prepare active opened 0 1 8 (.submit 3 0 0)).isNone
#guard (AuctionPosted.prepare active opened 0 1 8 (.submit 1 (2*unit - 1) 1000000)).isNone
#guard (AuctionPosted.prepare active opened 0 1 8 (.submit 1 (2*unit) 1000000)).isSome
""", ROOT / "formal")

    def test_exits_sign_only_order_name(self):
        check_bundle(MODEL + """
#guard run active cancel bid == some (0,.cancel,8,.cancel)
#guard run manager settle bid == some (0,.settle,8,.settle)
#guard draft manager settle bid == run manager settle bid
#guard (run manager cancel bid).isNone
#guard run active cancel [("order_id","ask")] == some (0,.cancel,9,.cancel)
#guard restore users active resolve 0 AuctionPostedExamples.cancel.approval.ticket.request ==
  some (3,0,.cancel,8,.cancel)
#guard restore users manager resolve 0 AuctionPostedExamples.settle.approval.ticket.request ==
  some (6,0,.settle,8,.settle)
#guard [[],args,bid ++ bid,bid ++ [("epoch","7")],bid ++ [("recipient","alice")],
  bid ++ [("amount","1")],[("order_id","unknown")]].all fun bad =>
    (run active cancel bad).isNone && (draft manager settle bad).isNone
-- The archive and the authenticated caller determine settlement eligibility.
#guard (AuctionPosted.prepare manager start 2 6 8 .settle).isNone
#guard (AuctionPosted.prepare manager start 0 6 9 .settle).isNone
#guard (AuctionPosted.prepare manager paid 0 6 8 .settle).isNone
#guard (AuctionPosted.prepare active cancelled 0 4 8 .cancel).isNone
#guard (AuctionPosted.prepare active funded 2 3 8 .cancel).isNone
""", ROOT / "formal")

    def test_equal_amount_legs_preserve_asset_and_position(self):
        check_bundle(MODEL + """
def payout := AuctionPosted.payout archive [] first 0
def pair := lines manager archive.epoch first.slot payout
def base : Ledger.Op 3 := ⟨10,.transfer 1 0 unit⟩
def quote : Ledger.Op 3 := ⟨20,.transfer 1 0 unit⟩
#guard pair == [⟨.proceeds,10,unit⟩,⟨.refund,20,unit⟩]
#guard pair.map (Line.op 1 (0 : Fin 3)) == pay.inv.ops
#guard lines manager archive.epoch second.slot ⟨3,2,3,1,0⟩ ==
  [⟨.proceeds,20,3*unit⟩,⟨.refund,10,unit⟩]
#guard lines manager archive.epoch first.slot ⟨3,0,0,0,2⟩ == [⟨.refund,20,2*unit⟩]
#guard lines manager archive.epoch second.slot ⟨3,1,1,0,0⟩ == [⟨.proceeds,20,unit⟩]
example : Located manager 0 pair [] base [quote] := CodeEpochSigned.settleAt rfl
example : Located manager 0 pair [base] quote [] := CodeEpochSigned.settleAt rfl
example : ¬ Located manager 0 pair [quote] base [] := fun h => absurd h.batch (by decide)
example : ¬ Located manager 0 pair [base] ⟨20,.transfer 1 2 unit⟩ [] :=
  fun h => absurd h.batch (by decide)
""", ROOT / "formal")

    def test_cancelled_name_stays_retired(self):
        check_bundle(MODEL + """
example : CodeEpochSigned.Retired active cancelled 8 := by
  obtain ⟨_,_,_,_,_,_,placed⟩ := AuctionPosted.applied
    (show Ledger.run fund.inv.auth opened.ledger fund.inv.ops = some funded.ledger from rfl)
    AuctionPostedExamples.active_steps.1
  obtain ⟨_,a,r,actor,id,i,app⟩ := AuctionPosted.applied
    (show Ledger.run refund.inv.auth funded.ledger refund.inv.ops = some cancelled.ledger from rfl)
    AuctionPostedExamples.active_steps.2.1
  have approval := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    AuctionPostedExamples.picked.2.1
  cases Option.some.inj approval
  have route := congrArg AuctionPosted.route app.entry
  rw [AuctionPosted.named] at route
  have method : Route.cancel = r := Option.some.inj route
  subst r
  have request := CodeEpochSigned.readback app AuctionPostedExamples.active_steps.2.1
  have task : ((8 : Nat),Action.cancel) = (id,i) := Option.some.inj request
  cases task
  have ready := (placed.preserved AuctionPostedExamples.initial).1
  have paidOrder := CodeEpochSigned.paid app ready (AuctionPosted.Retained.refl cancelled)
    (show refund.inv.ops = [] ++ ⟨20,.transfer 1 0 (2*unit)⟩ :: [] from rfl)
  exact paidOrder.2.2.1
""", ROOT / "formal")

    def test_full_active_and_archive_steps(self):
        check_bundle(MODEL + """
example : ∃ a r actor id i,
    AuctionPosted.Applied policy active opened fund funded a r actor id i ∧
    CodeEpochSigned.Paid active opened funded cancelled a.ticket actor []
      ⟨20,.transfer 0 1 (2*unit)⟩ [] r id i := by
  obtain ⟨_,a,r,actor,id,i,app⟩ := AuctionPosted.applied
    (show Ledger.run fund.inv.auth opened.ledger fund.inv.ops = some funded.ledger from rfl)
    AuctionPostedExamples.active_steps.1
  obtain ⟨_,_,_,_,_,_,cancelledOrder⟩ := AuctionPosted.applied
    (show Ledger.run refund.inv.auth funded.ledger refund.inv.ops = some cancelled.ledger from rfl)
    AuctionPostedExamples.active_steps.2.1
  have ready := (app.preserved AuctionPostedExamples.initial).1
  have later := (cancelledOrder.preserved ready).2.1
  exact ⟨a,r,actor,id,i,app,CodeEpochSigned.paid app AuctionPostedExamples.initial later rfl⟩
example : ∃ a r actor id i req,
    AuctionPosted.Applied policy manager start pay paid a r actor id i ∧
    restore users manager resolve a.ticket.key req = some (manager.now a.ticket,actor,r,id,i) ∧
    manager.assetOps a.ticket = true ∧ pay.inv.entry.mutable = true ∧ pay.inv.entry.role = .assetOps ∧
    CodeEpochSigned.Paid manager start paid paid a.ticket actor [⟨10,.transfer 1 0 unit⟩]
      ⟨20,.transfer 1 0 unit⟩ [] r id i := by
  have ran : Ledger.run pay.inv.auth start.ledger pay.inv.ops = some paid.ledger := rfl
  obtain ⟨_,a,r,actor,id,i,app⟩ := AuctionPosted.applied ran AuctionPostedExamples.settlement.1
  have read := CodeEpochSigned.readback app AuctionPostedExamples.settlement.1
  obtain ⟨req,tag,_⟩ := WriterBody.recovered app.approved
  have hit := CodeEpochSigned.parsed app read
  obtain ⟨grant,mutable,role⟩ := CodeEpochSigned.role app (entries := [pay.inv.entry])
    (by decide +kernel) List.mem_cons_self (.here _)
  refine ⟨a,r,actor,id,i,req.val,app,?_,grant,mutable,role,
    CodeEpochSigned.paid app AuctionPostedExamples.ready (.refl _) rfl⟩
  change CodeEpochSigned.restore policy.users manager policy.resolve _ _ = _
  simp only [restore,WriterBody.restored app.approved tag,Option.bind_eq_bind,Option.bind_some,hit]
  rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
