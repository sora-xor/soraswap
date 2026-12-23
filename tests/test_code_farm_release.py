# SPDX-License-Identifier: Apache-2.0
"""Check signed requests against compiled farm payments, grants and registry membership."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_farm_image import _farm, _table, _words
from test_code_farm_origins import MODEL as SIGNED, POSTED
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
MODEL = "import SoraSwap.CodeFarmRelease\n" + SIGNED + """
open CodeFarmRelease (reconstruct)
open FarmPostedExamples (staked funded paid payOnly)
open FarmTicketExamples (ticket)
open PostedExamples (allow)
def host : CodeFarmClaim.Host := {scale := some 0}
theorem accurate : CodeFarmClaim.Accurate host (manager 7).venue :=
  ⟨rfl,rfl,rfl,by decide,rfl⟩
def entries := FarmPostedExamples.items.map fun i => (PostedExamples.call i).inv.entry
def payment (file : CodeImage.File) (s : FarmCalls.Snapshot 3) (req : CanonicalRequest.Accepted)
    (grant : Ledger.Admit 3 := allow) (height := 7) (catalog := entries) :=
  (reconstruct file host catalog policy (manager height) s grant 0 req).bind fun (v,y,row) =>
    match row.op.action with
    | .transfer src dst q =>
      some (row.entry.name,row.op.asset,src.val,dst.val,q,y.caller.val,y.amount,
            v.farm.slot,v.ledger.balance 10 0,v.ledger.balance 10 1,v.payments.length)
    | _ => none
"""


class FarmReleaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmRelease", "SoraSwap.FarmAuditExamples")
        cls.image = MODEL + f"def file : CodeImage.File := {_farm(_table(), _words())}\n"

    def test_signed_inputs_recompute_four_transfers(self):
        check_bundle(self.image + """
#guard payment file start accepted ==
  some ("farms.farm.stake",10,0,1,2*unit,0,2*unit,4,4*unit,3*unit,1)
#guard payment file staked (ticket FarmPostedExamples.fund) ==
  some ("farms.farm.fund_rewards",10,0,1,4*unit,0,4*unit,5,0,7*unit,2)
#guard payment file funded (ticket FarmPostedExamples.claim) payOnly ==
  some ("farms.farm.claim",10,1,0,2*unit,0,2*unit,7,2*unit,5*unit,3)
#guard payment file paid (ticket FarmPostedExamples.unstake) ==
  some ("farms.farm.unstake",10,1,0,2*unit,0,2*unit,8,4*unit,3*unit,4)
#guard payment file funded (ticket FarmPostedExamples.claim) payOnly 6 ==
  some ("farms.farm.claim",10,1,0,unit,0,unit,6,unit,6*unit,3)
#guard (payment file paid (ticket FarmPostedExamples.claim)).isNone
#guard (payment file funded (ticket FarmPostedExamples.claim) (fun _ _ => false)).isNone
""", ROOT / "formal")

    def test_ambiguous_registry_and_wrong_permissions(self):
        check_bundle(self.image + """
def wrongRole := entries.map fun e => {e with role := AssetAccess.Role.anyone}
def immutable := entries.map fun e => {e with mutable := false}
#guard [[],entries ++ entries,wrongRole,immutable].all fun bad =>
  (payment file start accepted allow 7 bad).isNone
#guard (payment file start accepted (fun _ _ => false)).isNone
def changed := {file with raw := file.raw ^^^ (1 <<< (8*file.offset+32*1656))}
#guard (payment changed start accepted).isNone
#guard (CodeFarmRelease.replay file host policy {manager 7 with address := "other"}
  start allow 0 accepted).isNone
#guard (CodeFarmRelease.replay file host {policy with approvals := []}
  (manager 7) start allow 0 accepted).isSome
""", ROOT / "formal")

    def test_checked_stake_uses_exact_journal_and_authorization(self):
        check_bundle(MODEL + POSTED + """
example {images : List CodePolicy.Loaded} {bundle : List AssetAccess.Entry}
    (verified : CodeFarmImage.Bundle images bundle) (listed : row.entry ∈ bundle) :
    ∃ img ∈ images, ∃ s v pay grant,
      CodeFarmImage.Checked img ∧ row.entry.role = .assetOps ∧
      reconstruct img.file host bundle policy (manager 7) s grant 0 accepted = some (v,pay,row) ∧
      CodeFarmPayment.move img.file (manager 7).venue pay = some (.send row.op) ∧
      grant s.ledger row.op = true ∧ Ledger.step grant s.ledger row.op = some v.ledger ∧
      SharedSafety.Protected refused 0 := by
  obtain ⟨_,_,_,a,req,s,v,r,actor,i,q,e,j,msg,release⟩ :=
    CodeFarmRelease.atRow verified accurate directory checked (fun _ => rfl)
      (FarmPosted.initial (manager 7) 3) FarmAllowanceExamples.replayed.2 single
  obtain ⟨img,mem,computed⟩ := release.present
  have tag : some (0,accepted) = some (a.ticket.key,req) := release.receipt.identified
  obtain ⟨key,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  have member := release.registered.unique listed
    (release.label.trans release.registered.2.2.1)
  refine ⟨img,mem,s,v,_,_,computed.imageChecked,?_,?_,computed.transfer,release.grant,
    release.settled,?_⟩
  · rw [member]
    exact release.registered.2.2.2.2
  · rw [key]
    exact computed.exactRow listed
  · rw [key]
    exact release.secure.privateKey
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
