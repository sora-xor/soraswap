# SPDX-License-Identifier: Apache-2.0
"""Signed seed requests and the precise transfer selected inside each batch."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeSeedSigned
import SoraSwap.SeedPostedExamples
import SoraSwap.BrowserExample
open SoraSwap
open CodeSeedSigned (decode prepare restore pair sale)
open SeedPostedExamples (manager unit first second start fund funded pay paid policy)
open SeedExamples (resolve)
open AssetPermitExamples (users)
open SeedPosted (Action Route)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
deriving instance DecidableEq for SeedPosted.Action
def direct := SeedPostedExamples.Direct.manager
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
def run (c : SeedPosted.Manager 4) (method : String) (args : AssetPayload.Fields) :=
  decode users c resolve 0 (req "alice" c.address method args)
def draft (c : SeedPosted.Manager 4) (method : String) (args : AssetPayload.Fields) :=
  prepare users c resolve 0 (prep "alice" c.address method args)
def seed := "seed_liquidity"
def finish := "finalize_sale_activation"
def amounts := [("amount_in","1"),("min_out","2")]
def name := [("sale","first")]
def top := [("claim_inventory_amount","1")]
"""


class SeedSignedTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeSeedSigned", "SoraSwap.SeedPostedExamples",
                           "SoraSwap.BrowserExample")

    def test_direct_pair_and_target(self):
        check_bundle(MODEL + """
#guard run direct seed amounts == some (0,.executor,.direct unit (2*unit))
#guard draft direct seed amounts.reverse == run direct seed amounts
#guard run direct seed [("amount_in","1.25"),("min_out","0.5")] ==
  some (0,.executor,.direct (125*10^26) (5*10^27))
#guard run direct seed [("amount_in","2"),("min_out","1")] != run direct seed amounts
#guard [[],name,amounts ++ name,amounts ++ amounts,amounts.take 1,amounts.drop 1,
   [("amount_in","1.0"),("min_out","2")],[("amount_in","1"),("min_out","-2")]].all
   fun args => (run direct seed args).isNone && (draft direct seed args).isNone
#guard (run {direct with mode := .factory} seed amounts).isNone
#guard (run {manager with mode := .executor} seed name).isNone
#guard (decode users direct resolve 0 (req "alice" manager.address seed name)).isNone
#guard (decode users direct resolve 0 (req "bob" direct.address seed amounts)).isNone
#guard (prepare users manager resolve 0 (prep "bob" manager.address seed name)).isNone
#guard (run direct finish (name ++ top)).isNone
""", ROOT / "formal")

    def test_factory_arguments_and_plan_are_separate(self):
        check_bundle(MODEL + """
#guard run manager seed name == some (0,.seed,.sale 1 none)
#guard run manager finish (top ++ name) == some (0,.finalize,.sale 1 (some unit))
#guard run manager finish (name ++ [("claim_inventory_amount","0")]) ==
  some (0,.finalize,.sale 1 (some 0))
#guard run manager seed name == run {manager with plans := fun _ => none} seed name
#guard draft manager finish second.approval.ticket.args == some (0,.finalize,.sale 2 (some unit))
#guard restore users manager resolve 0 first.approval.ticket.request == some (3,0,.seed,.sale 1 none)
#guard restore users {manager with now := fun _ => 6} resolve 0 second.approval.ticket.request ==
  some (6,0,.finalize,.sale 2 (some unit))
#guard [[],name ++ name,name ++ amounts,name ++ top,[("sale","unknown")]].all
  fun args => (run manager seed args).isNone
#guard [[],name,top,name ++ top ++ top,name ++ top ++ amounts,name ++ [("claim_inventory_amount","01")],
  [("sale","unknown")] ++ top].all fun args => (draft manager finish args).isNone
#guard (run manager "close_sale" name).isNone
""", ROOT / "formal")

    def test_exact_position_with_zero_one_or_two_optional_legs(self):
        check_bundle(MODEL + """
def four := pair direct unit (2*unit)
def lines (refill released : Nat) := sale manager 2 0 refill unit (2*unit) released
def core := [CodeSeedSigned.Purpose.stageBase,.stageQuote,.depositBase,.depositQuote]
#guard four.map (·.op) == SeedPostedExamples.Direct.pay.inv.ops
#guard (lines 0 (2*unit)).map (·.op) == fund.inv.ops
#guard (lines unit (2*unit)).map (·.op) == pay.inv.ops
#guard (lines 0 0).map (·.purpose) == core
#guard (lines unit 0).map (·.purpose) == .inventory :: core
#guard (lines 0 unit).map (·.purpose) == core ++ [.treasury]
#guard (lines unit unit).map (·.purpose) == .inventory :: core ++ [.treasury]
#guard ((lines unit unit)[3]?).map (·.op) == some ⟨10,.transfer 2 3 unit⟩
#guard ((lines unit unit)[5]?).map (·.op) == some ⟨10,.transfer 1 0 unit⟩
example : CodeSeedSigned.Located (lines unit (2*unit)) (pay.inv.ops.take 4)
    ⟨20,.transfer 2 3 (2*unit)⟩ (pay.inv.ops.drop 5) :=
  CodeSeedSigned.saleAt (by decide) (by decide) rfl
example : CodeSeedSigned.Located four (SeedPostedExamples.Direct.pay.inv.ops.take 3)
    ⟨20,.transfer 2 3 (2*unit)⟩ [] :=
  CodeSeedSigned.pairAt (by decide) (by decide) rfl
example : ¬ CodeSeedSigned.Located (lines unit (2*unit)) (pay.inv.ops.take 4)
    ⟨20,.transfer 2 0 (2*unit)⟩ (pay.inv.ops.drop 5) := fun h => absurd h.batch (by decide)
""", ROOT / "formal")

    def test_successful_batch_reconstructs_exact_ticket_and_role(self):
        check_bundle(MODEL + """
example : ∃ a r actor i req,
    SeedPosted.Applied policy manager funded pay paid a r actor i ∧
    SeedPosted.read manager a.ticket r = some i ∧
    restore users manager resolve a.ticket.key req = some (manager.now a.ticket,actor,r,i) ∧
    manager.assetOps a.ticket = true ∧ pay.inv.entry.mutable = true ∧ pay.inv.entry.role = .assetOps := by
  have ran : Ledger.run pay.inv.auth funded.ledger pay.inv.ops = some paid.ledger := rfl
  obtain ⟨_,a,r,actor,i,app⟩ := SeedPosted.applied ran SeedPostedExamples.steps.2.1
  obtain ⟨_,_,_,_,_,initial⟩ := SeedPosted.applied
    (show Ledger.run fund.inv.auth start.ledger fund.inv.ops = some funded.ledger from rfl)
    SeedPostedExamples.steps.1
  have ready := (initial.preserved SeedPostedExamples.ready).1
  have read := CodeSeedSigned.readback app ready SeedPostedExamples.steps.2.1
  obtain ⟨req,tag,_⟩ := WriterBody.recovered app.approved
  have hit := CodeSeedSigned.parsed app read
  refine ⟨a,r,actor,i,req.val,app,read,?_,CodeSeedSigned.role app (entries := [pay.inv.entry])
    (by decide +kernel) List.mem_cons_self (.left (.here _))⟩
  change CodeSeedSigned.restore policy.users manager policy.resolve _ _ = _
  simp only [restore,WriterBody.restored app.approved tag,Option.bind_eq_bind,Option.bind_some,hit]
  rfl
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
