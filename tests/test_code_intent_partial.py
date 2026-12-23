# SPDX-License-Identifier: Apache-2.0
"""Sparse asset definitions, accepted call replay and signed router journal rows."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_intent_commit import MODEL, _image
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
IMPORTS = """
import SoraSwap.CodeIntentPartial
import SoraSwap.CodeIntentApproval
"""
SPARSE = """
open CodeIntentHistory (Attempt Local accepted)
open CodeIntentPartial (Compatible)

def sparse (has : Ledger.Asset → Bool) : Registry :=
  fun a => if has a then market a else none

def both := sparse (fun a => a == 10 || a == 11)
def justInput := sparse (· == 10)
def justOutput := sparse (· == 11)
def missing := sparse (fun _ => false)

theorem compatible (has : Ledger.Asset → Bool) : Compatible (sparse has) cfg := by
  intro a found
  by_cases keep : has a
  · simp only [CodeIntentSelect.tick,sparse,keep,ite_true]
    by_cases same : a = 10 <;> simp [market,cfg,same]
  simp [sparse,keep] at found

theorem localBook : Local start := by simp [Local,start,EscrowExecution.Projection.initial]
theorem backed : Ledger.Backed till := by
  intro a
  by_cases x : a = 10 <;> by_cases y : a = 11 <;> simp [till,x,y] <;> decide +kernel

def attempts : List (Attempt 4) :=
  [⟨maker,4,offer⟩,⟨solver,4,.fill 7⟩,⟨maker,4,.cancel⟩,⟨solver,4,.fill 7⟩]
"""


class IntentPartialTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeIntentPartial", "SoraSwap.CodeIntentApproval")

    def test_only_read_definitions_are_required(self):
        check_bundle(IMPORTS + _image() + SPARSE + """
#guard (both 10 == some (some 27)) && (both 11 == some none) && (both 12).isNone
#guard [both,justInput].all fun m =>
  (execute image m cfg maker start 4 offer).isSome &&
    observe (commit image m cfg maker start 4 offer) == observe held
#guard [missing,justOutput].all fun m =>
  (execute image m cfg maker start 4 offer).isNone &&
    observe (commit image m cfg maker start 4 offer) == observe start
#guard [missing,justInput,justOutput].all fun m =>
  (execute image m cfg solver held 4 (.fill 7)).isNone &&
    observe (commit image m cfg solver held 4 (.fill 7)) == observe held
#guard (execute image both cfg solver held 4 (.fill 7)).isSome
#guard [missing,justInput,justOutput,both].all fun m =>
  let cancelled := commit image m cfg maker held 4 .cancel
  cancelled.ledger.balance 10 0 == 800 && cancelled.ledger.balance 10 1 == 0 &&
    (cancelled.book 4).bind (·.result) == some ⟨0,12,.cancelled⟩
""", ROOT / "formal")

    def test_accepted_positions_refine_and_replay(self):
        check_bundle(IMPORTS + _image() + SPARSE + """
def batch (m : Registry) := CodeIntentBatch.run image m cfg start attempts
#guard (batch both).2 == [true,true,false,false]
#guard (batch justInput).2 == [true,false,true,false]
#guard (batch justOutput).2 == [false,false,false,false]
#guard (batch missing).2 == [false,false,false,false]
#guard [both,justInput,justOutput,missing].all fun m =>
  let result := batch m
  let kept := accepted attempts result.2
  let replayed := CodeIntentHistory.run cfg start kept
  observe replayed.1 == observe result.1 && replayed.2 == List.replicate kept.length true

example {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x)
    (has : Ledger.Asset → Bool) (xs : List (Attempt 4)) :
    let result := CodeIntentBatch.run x.file (sparse has) cfg start xs
    let kept := accepted xs result.2
    CodeIntentHistory.run cfg start kept = (result.1,List.replicate kept.length true) :=
  (CodeIntentPartial.replay ok (compatible has) localBook xs).2

example {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x)
    (has : Ledger.Asset → Bool) {s : Escrow.State 4} (book : Local s)
    {i q : Nat} {out : Result 4} (r : Escrow.Row 4) (stored : s.book i = some r)
    (paid : execute x.file (sparse has) cfg solver s i (.fill q) = some out) :
    ((sparse has) r.terms.asset).isSome ∧
    ((sparse has) (CodeIntentSelect.stored r).output).isSome ∧
    EscrowExecution.Projection.execute .router cfg solver s i (.fill q) = some out := by
  obtain ⟨ready,refined⟩ := CodeIntentPartial.refineCall ok (compatible has) book paid
  obtain ⟨first,second⟩ := ready r stored
  exact ⟨first.1,second.1,refined⟩
""", ROOT / "formal")

    def test_sparse_registry_after_fresh_installation(self):
        check_bundle(IMPORTS + MODEL + SPARSE + """
open CodeIntentDeployment (deploy Installed Host)
def host : Host 4 := ⟨fun _ _ => true⟩
def installed : Installed 4 := ⟨cfg,start⟩
example {x : CodePolicy.Loaded} (ok : CodeIntentImage.Checked x)
    (has : Ledger.Asset → Bool) (xs : List (Attempt 4)) :
    let result := CodeIntentBatch.run x.file (sparse has) cfg start xs
    result.2.length = xs.length ∧ result.1.ledger.supply = till.supply ∧
    EscrowExecution.Covered cfg result.1 ∧ EscrowExecution.Separate cfg result.1 ∧
    Local result.1 := by
  have init : deploy x.file (sparse has) host cfg maker 1 3 till = some installed :=
    (CodeIntentDeployment.admitted ok).mpr ⟨by decide,rfl,rfl,rfl⟩
  obtain ⟨len,kept⟩ := CodeIntentPartial.installed ok init (compatible has) backed xs
  exact ⟨len,kept.supply,kept.covered,kept.separate,kept.localBook⟩
""", ROOT / "formal")

    def test_every_signed_row_has_an_ordered_reproduced_batch(self):
        check_bundle(IMPORTS + """
open SoraSwap
open MultiSigner (Step Row events journal)
open CodeIntentSigned (signed decode prepare)
variable {p : SignerTimeline.Population} {xs : List (Step p 4)}
  {d : PostedHistory.Policy 4} {start finish : EscrowPosted.State 4}
  {before after : List (Row 4)} {row : Row 4}
  {g : CodePolicy.Loaded} {m : CodeIntentSelect.Registry} {c : EscrowPosted.Manager 4}
example (ok : CodeIntentImage.Checked g) (venue : c.venue = .router)
    (reg : CodeIntentSelect.Consistent m c.config) (localBook : CodeIntentHistory.Local start.book)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users start.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : EscrowPosted.Ready c start)
    (scanned : PostedHistory.scan (EscrowPosted.step d c) start
      (PostedHistory.posted start.ledger xs) = some finish)
    (split : journal start.ledger xs = before ++ row :: after) :
    ∃ key req actor method id i l j delivery f proposal left right,
      row.tag = some (key,req) ∧ SharedSafety.Protected xs key ∧
      SharedSafety.Earliest (p := p) (n := 4) l key req j delivery ∧
      prepare d.users c d.resolve key delivery.prep = some (actor,method,signed id i) ∧
      decode d.users c d.resolve key req.val.body = some (actor,method,signed id i) ∧
      f.subject = id ∧ CodeIntentExecution.preview g.file f = some proposal ∧
      proposal.ops = left ++ row.op :: right := by
  obtain ⟨l,call,_,left,right,_,_,_,approval,req,_,_,_,_,_,_,_,receipt,secure,
    ⟨j,delivery,earliest,_,prepared⟩,_,reproduced,_,_,_,_,decoded,_⟩ :=
    CodeIntentApproval.atRow ok venue reg localBook directory accepted codec initial scanned split
  obtain ⟨_,f,proposal,_,subject,preview,_,ops,_⟩ := reproduced
  exact ⟨_,_,_,_,_,_,l,j,delivery,f,proposal,left,right,receipt.identified,secure.privateKey,
    earliest,prepared,decoded,subject,preview,ops.trans receipt.inside⟩
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
