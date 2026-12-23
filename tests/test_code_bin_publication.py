# SPDX-License-Identifier: Apache-2.0
"""Replay and disclosure across synthetic quote and settlement boundaries."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeBinPublication
import SoraSwap.CodeBinExample
import SoraSwap.PermitFunding
open SoraSwap SoraSwap.CodeBinExample SoraSwap.CodeBinTranscript
open SoraSwap.PermitFunding (people)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

def first : Row := ⟨0,⟨100,109,300,10000,0,100000,1,0,10,0⟩,99⟩
def second : Row := ⟨1,⟨80,400,200,10000,-1,100000,1,0,10,0⟩,179⟩
def rows := [first,second]
"""

SCAN = MODEL + """
def key := SigningKeys.encode .secret true (people.secret 0)
def grant (ts : List String) : ClientEcho.Credentials := ⟨none,none,key :: ts⟩
def parts (last : String) := (true,ClientEcho.utf8 last) :: CodeBinPublication.chunks rows
def check (c : ClientEcho.Credentials) (ts : List String) (last : String) :=
  PrivateCoverage.scan ⟨id,id,id⟩ c
    [SignerTimeline.Event.send (p := people) 0 (.browser BrowserExample.delivery)]
    [] ts (parts last)
def crosses (token : String) :=
  !(parts "731").any (fun c => decide (List.IsInfix (ClientEcho.utf8 token) c.2))
    && !check (grant [token]) [token] "731"
"""


class BinPublicationTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinSettlement", "SoraSwap.CodeBinExample",
                           "SoraSwap.PermitFunding")

    def test_same_signed_payment_and_disclosure(self):
        check_bundle("""
import SoraSwap.CodeBinSettlement
open SoraSwap
open CodeRouteAttribution (History Audited read)
open CodeBinPublication (Receipt passes output)
open CodeBinSettlement (Paid)
open CodeRoutePublication (Safe)
open MultiSigner (events)

example {compiled : List CodePolicy.Loaded} {bundle : List AssetAccess.Entry}
    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
    (routeBundle : CodeRouteBundle.Bundle compiled bundle hash dir)
    (binPrograms : CodeBinBundle.Bundle compiled bundle) {p : SignerTimeline.Population} {n : Nat}
    {x : CodePolicy.Loaded} (mem : x ∈ compiled) (router : x.file.owner = CodeSwap.owner)
    (h : History p n) (ok : Audited h) (e : CodeBinEval.Host)
    (sc : CodeBinOffer.Scales e h.pool.terms) (id : Int)
    (different : read x h id ≠ CodeRouteMirror.readRow x.file h.base id) :
    ∃ s t rs, Receipt x e h id s t rs ∧ Paid h s t ∧
      (∀ (names : CodePublicFrame.Names n) scope c k idle texts,
        passes h names scope rs c k idle texts = true →
        ∃ files, output x h names scope rs = some files ∧
          let raw := (files.map Prod.snd).flatten
          Safe p s.approval.ticket.key c texts raw ∧ Safe p s.profile c texts raw ∧
          ∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle → Safe p i c texts raw) := by
  have a := routeBundle.all x mem router
  have b := (binPrograms.all x mem router).toChecked
  obtain ⟨s,t,rs,record,paid,_⟩ := CodeBinSettlement.changed a b ok sc different
  exact ⟨s,t,rs,record,paid,fun _ _ _ _ _ _ scan =>
    (CodeBinPublication.protectedOutput a record scan).2⟩
""", ROOT / "formal")

    def test_rebuild_and_decode(self):
        check_bundle(MODEL + """
theorem collected {f : CodeImage.File} (img : CodeBinBundle.Checked f) :
    collect f host pool step [0,1] 300 = some rows := by
  simp only [collect,CodeBinImage.refines img]
  rfl
theorem decoded : readable rows = true := by decide +kernel
example {f : CodeImage.File} (img : CodeBinBundle.Checked f) :
    (CodeBinPayload.compact (some second.request)).bind (CodeBinImage.run f host) =
      some 179 := CodeBinTranscript.wire (collected img) decoded second (by simp [rows])
example : observe (rebuild pool rows 300) =
    ([0,1],0,297,3,278,[(0,199,10,1),(1,278,221,2)]) := by rfl
example : readable [{first with query := {first.query with feePips := 2^511}}] = false := by
  decide +kernel
""", ROOT / "formal")

    def test_complete_coverage(self):
        check_bundle(SCAN + """
example : check (grant []) [] "731" = true := by decide +kernel
example : check ⟨none,none,[]⟩ [] "731" = false := by decide +kernel
example : check (grant []) ["unlisted"] "731" = false := by decide +kernel
example : check (grant []) [] key = false := by decide +kernel
""", ROOT / "formal")

    def test_split_private_text(self):
        check_bundle(SCAN + r"""
-- Final history field to JSON, JSON to quantity and quantity to next JSON.
example : crosses "731{\"reserve" = true := by decide +kernel
example : crosses "\"}0.000" = true := by decide +kernel
example : crosses "99{\"reserve" = true := by decide +kernel
""", ROOT / "formal")
