# SPDX-License-Identifier: Apache-2.0
"""End-to-end regressions for the compiled planner and its private heap."""
import unittest

from lean_test_support import build_lean_modules
from test_code_fill_loop import LINKED, ROOT, check_bundle

MODEL = "import SoraSwap.CodePlanEvidence\n" + LINKED + """
open CodePlanExecution (plan)
open CodeBinExample (strict)
def stale : FillReader.Reg := fun _ => .raw 8
"""

PAYMENT = """
def before := FillRoute.opening pool stock opening
def denial : Ledger.Admit 3 := fun _ op => op.asset != 11
def draft (f : CodeImage.File) :=
  CodePlanSettlement.prepare f (env 0) (venue pool) 0 edge 300 278 true dirty stale stock

theorem completePayment (ok : Checked x) :
    (CodePlanInvoke.run x.file (env 0) (venue pool) edge 300 278 true dirty stale stock).map
      (fun (r,z) => (r,z.addresses,observeBin z 1)) =
      some (⟨[278],[.fills edge,.transfer 4310 0 1 10 300,.transfer 4310 1 0 11 278]⟩,
        [edge+16,edge+24,edge+32,edge+40,edge+48,edge+56,edge+64,edge+72],
        [278,221,2,0,2 * 10^28,0]) := by
  rw [CodePlanInvoke.agrees ok allocated trader.links,
    CodeFillPlan.complete ok trader _ _ _ _ dirty stale linked allocated]
  rfl

theorem partialPayment (ok : Checked x) :
    (CodePlanSettlement.prepare x.file (env 0) (venue limited) 0 edge 300 215 false dirty stale stock).map
      (fun a => (a.used,a.paid,row (a.reads 1))) = some (230,215,some (1,208,284,2,0,2 * 10^28)) := by
  rw [CodePlanSettlement.prepared ok capped allocated,
    CodeFillCommit.prepared ok capped _ _ _ _ dirty stale linked allocated,prepared ok capped]
  rfl

theorem transfer (ok : Checked x) :
    let z := FillRoute.commit allow before (draft x.file)
    z.ledger.balance 10 0 = 0 ∧ z.ledger.balance 10 1 = 560 ∧
    z.ledger.balance 11 0 = 278 ∧ z.ledger.balance 11 1 = 631 ∧
    row (z.views 0) = some (1,199,10,1,0,10^28) ∧
    row (z.views 1) = some (1,278,221,2,0,2 * 10^28) := by
  have eq : FillRoute.commit allow before (draft x.file) = _ :=
    CodePlanSettlement.committed ok trader allocated 300 278 true dirty stale linked
      allow opening prior
  rw [eq,prepared ok trader,show (venue pool).pool = CodeBinExample.pool from rfl,
    CodeBinExample.full]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem denied (ok : Checked x) : FillRoute.commit denial before (draft x.file) = before := by
  have eq : FillRoute.commit denial before (draft x.file) = _ :=
    CodePlanSettlement.committed ok trader allocated 300 278 true dirty stale linked
      denial opening prior
  rw [eq,prepared ok trader,show (venue pool).pool = CodeBinExample.pool from rfl,
    CodeBinExample.full]
  rfl
"""


class PlanExecutionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeBinExample", "SoraSwap.CodePoolRouter",
                           "SoraSwap.CodePlanEvidence")

    def test_private_heap_and_exit_codes(self):
        check_bundle(MODEL + """
open CodePlanExit (run)
open CodePlanFetch (outer)
example (ok : Checked x) : run (CodePlanFetch.read x.file outer) ⟨false,true,false,false⟩ = some (.rejected 29) ∧
    run (CodePlanFetch.read x.file outer) ⟨true,true,false,false⟩ = some (.rejected 30) ∧
    run (CodePlanFetch.read x.file outer) ⟨true,false,false,false⟩ = some (.rejected 31) ∧
    run (CodePlanFetch.read x.file outer) ⟨true,false,false,true⟩ = some .success := by
  exact ⟨CodePlanExit.returned ok.planner _,CodePlanExit.returned ok.planner _,CodePlanExit.returned ok.planner _,
    CodePlanExit.returned ok.planner _⟩

example (ok : Checked x) :
    (plan x.file pool edge 300 278 true dirty).map (fun (words,h) =>
      (words,[edge,edge+8,edge+16,edge+72,edge+80].map h)) =
      some ((300,278,edge),[.raw 2,.raw 64,.integer 0,.quantity 2,.quantity 733]) := by
  rw [CodePlanExecution.exact ok allocated valid,CodeBinExample.full]
  rfl
""", ROOT / "formal")

    def test_caps_and_rejections(self):
        check_bundle(MODEL + """
example (ok : Checked x) :
    plan x.file pool edge 300 279 true dirty = none ∧
    plan x.file pool edge 0 0 false dirty = none ∧
    plan x.file limited edge 300 215 true dirty = none ∧
    (plan x.file limited edge 300 215 false dirty).map Prod.fst = some (230,215,edge) ∧
    (plan x.file strict edge 300 99 false dirty).map Prod.fst = some (100,99,edge) := by
  simp only [CodePlanExecution.exact ok allocated (p := pool) valid,
    CodePlanExecution.exact ok allocated (p := limited) valid,
    CodePlanExecution.exact ok allocated (p := strict) valid]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
""", ROOT / "formal")

    def test_posted_payments_and_rollback(self):
        check_bundle(MODEL + PAYMENT, ROOT / "formal")

    def test_host_binding_and_secret_dependent_buffers(self):
        check_bundle(MODEL + """
open CodePlanRealization (maps bound)
def wrong := { maps (venue pool) with asset := fun _ => 11 }

example : CodePlanLoaded.prepare x.file (env 0) wrong (venue pool) 0 edge 300 278 true
    dirty stale stock = none :=
  CodePlanLoaded.refused (.inl (by decide +kernel)) _ _ _ _ _ _ _ _

example (ok : Checked x) (q m : Nat) (full : Bool) (auth : Ledger.Admit 3) :
    let stage := fun (b : Nat) (old : Heap) (r : FillReader.Reg) =>
      CodePlanLoaded.prepare x.file (env 0) (maps (venue pool)) (venue pool) 0 b q m full old r stock
    let before := FillRoute.opening pool stock opening
    stage edge dirty stale = stage 8 blank regs ∧
    FillRoute.commit auth before (stage edge dirty stale) =
      FillRoute.commit auth before (stage 8 blank regs) := by
  let location (k : Privacy.Secrets) := if k.privateKey = "" then edge else 8
  have region : ∀ k, FillHeap.Allocated (location k) := by
    intro k
    unfold location
    split
    · exact allocated
    · unfold FillHeap.Allocated
      decide +kernel
  exact CodePlanLoaded.hidden (fun _ => x) (fun _ => env 0) (fun _ => maps (venue pool))
    location (fun k => if k.privateKey = "" then dirty else blank)
    (fun k => if k.privateKey = "" then stale else regs) (fun _ => ok) (fun _ => trader)
    (fun _ => bound _) region q m full stock auth opening ⟨"",""⟩ ⟨"a","b"⟩
""", ROOT / "formal")

    def test_whole_batch_release(self):
        check_bundle(MODEL + """
open CodePlanRelease (release)
open CodeFillBatch (Payment Protected)
open CodePoolPrivacy (Chunks)
example (prior later : Chunks) : release [] prior later = none := by
  rw [CodePlanRelease.checked]
  rfl

example (a b : Payment) (prior later files : Chunks)
    (passed : release [a,b] prior later = some files) :
    let raw := (files.map Prod.snd).flatten
    CodePlanReceipt.Matched a ∧ Protected a raw ∧ CodePlanReceipt.Matched b ∧ Protected b raw := by
  have both := (CodePlanRelease.protectedOutput passed).2
  have left := both a (by simp)
  exact ⟨left.1,left.2,both b (by simp)⟩
""", ROOT / "formal")
