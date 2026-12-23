# SPDX-License-Identifier: Apache-2.0
"""Require the pool's C10 control, posting and disclosure proofs on one image."""
import os
from pathlib import Path
import sys
from types import SimpleNamespace
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_c10 as proof
from check_asset_access import check_bundle


POOL_ADMISSION = """
open SoraSwap

namespace PoolAdmission
open CodeC10DlmmInvocation (choose)
open CodeC10DlmmChild (arguments quantities)
open CodeC10ChildCapture (Tape)
open CodePoolTable (Method)
open CodePoolBundle (root)

def offer : Tape := ⟨[⟨.quantity,25,0⟩,⟨.quantity,17,0⟩],none⟩

-- Use the compiled public descriptor and the actual entry in the policy.
-- Only initialize the frame. No host reply is provided.
def start (method : Method) (side : Bool) (params : Tape) := do
  let pool ← compiled.find? (fun x : CodeC10Policy.Loaded => x.file.owner == CodePoolABI.owner)
  let src ← bundle.find? (fun a : AssetAccess.Entry => a.name == CodeC10Chain.qualified (pool,root method))
  let seed : CodeC10ArgumentBrowser.Seed :=
    ⟨src,⟨pool,1000,fun _ _ _ _ => none⟩,root method,0,
      CodeC10ArgumentHeap.fresh,fun _ => 0,fun _ => 0xa5⟩
  let j ← CodeC10ChildLaunch.enter seed 1 params
  let k ← choose compiled bundle [] (fun _ => none) j none side (25*10^28) (17*10^28) true
  arguments k

set_option exponentiation.threshold 512
example : start .base true offer = some (quantities (25*10^28) (17*10^28)) := by decide +kernel
example : start .quoteSide false offer = some (quantities (25*10^28) (17*10^28)) := by decide +kernel
example : start .base false offer = none := by decide +kernel
example : start .quoteSide false ⟨[⟨.quantity,25,0⟩],none⟩ = none := by decide +kernel
end PoolAdmission
"""


class PoolC10(unittest.TestCase):
    def test_readback_and_rollback(self):
        from test_code_fill_loop import LINKED
        build_lean_modules("SoraSwap.CodeC10PoolSwap", "SoraSwap.CodeBinExample",
                           "SoraSwap.CodePoolRouter", "SoraSwap.CodeFillCommit")
        check_bundle("import SoraSwap.CodeC10PoolSwap\n" + LINKED + """
open SoraSwap.CodeC10PoolSwap
variable {y : SoraSwap.CodeC10Policy.Loaded}

def denySecond : Ledger.Admit 3 := fun _ op => op.asset != 11

example (ok : SoraSwap.CodeC10Pool.Checked y) (old : Heap) (reg : FillReader.Reg) :
    let out := SoraSwap.CodeC10PoolSwap.commit y.file (env 0) (venue pool)
      edge 300 278 true old reg stock allow opening
    out.1.balance 10 0 = 0 ∧ out.1.balance 10 1 = 560 ∧
    out.1.balance 11 0 = 278 ∧ out.1.balance 11 1 = 631 ∧
    out.2.1 = 1 ∧
    (out.2.2 0 true).reserve = 199 ∧ (out.2.2 0 true).pot = 1 ∧
    (out.2.2 1 false).reserve = 221 ∧ (out.2.2 1 true).pot = 2 := by
  rw [commitExact ok trader allocated linked]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example : (Ledger.run denySecond opening (fullPlan.ops.take 1)).isSome ∧
    (Ledger.run denySecond opening fullPlan.ops).isNone := by decide +kernel

example (ok : SoraSwap.CodeC10Pool.Checked y) :
    SoraSwap.CodeC10PoolSwap.commit y.file (env 0) (venue pool)
      edge 300 278 true dirty regs stock denySecond opening = (opening,pool.active,stock) := by
  rw [commitExact ok trader allocated linked]
  rfl

example (ok : SoraSwap.CodeC10Pool.Checked y) :
    SoraSwap.CodeC10PoolSwap.commit y.file (env 0) (venue pool)
      edge 300 279 true dirty regs stock allow opening = (opening,pool.active,stock) := by
  rw [commitExact ok trader allocated linked]
  rfl

example (ok : SoraSwap.CodeC10Pool.Checked y) :
    (SoraSwap.CodeC10PoolSwap.prepare y.file (env 0) (venue limited)
      edge 300 215 false dirty regs stock).map (fun z => (z.1.result,z.1.ops)) =
        some (215,IndexedSwap.transfers 10 11 (0 : Fin 3) 1 0 230 215) := by
  rw [SoraSwap.CodeC10PoolSwap.prepared ok capped allocated linked]
  rfl
""", ROOT / "formal")

    def test_routed_last_leg(self):
        from test_code_fill_loop import LINKED
        build_lean_modules("SoraSwap.CodeC10RoutedSwap", "SoraSwap.CodeBinExample",
                           "SoraSwap.CodePoolRouter", "SoraSwap.CodeFillCommit")
        check_bundle("import SoraSwap.CodeC10RoutedSwap\n" + LINKED + """
def context : CodeQuoteEval.Inputs :=
  ⟨fun k => match k with
    | 14 => 10 | 15 => 11 | 16 => 2 | 18 => 72 | _ => 0,
    fun _ => true,fun _ => none,fun _ _ => 0⟩
theorem outer : CodeRoutePool.Snapshot (venue pool) context 0 72 :=
  ⟨rfl,rfl,fun b => by cases b <;> rfl,rfl⟩

def denyLast : Ledger.Admit 3 := fun _ op =>
  match op.action with
  | .transfer _ dst _ => dst != 0
  | _ => false

def four := Flows.route 10 11 (0 : Fin 3) 2 1 300 278
example : (Ledger.run denyLast opening (four.take 3)).isSome ∧
    (Ledger.run denyLast opening four).isNone := by decide +kernel

variable {router child : CodeC10Policy.Loaded}
  (ok : CodeC10RouteTable.Verified router.file) (image : CodeC10Pool.Checked child)
include ok image

example : CodeC10RoutedSwap.commit router.file child.file context (env 2) (venue pool)
    72 edge dirty regs stock 0 .base 300 1 278 denyLast opening =
      (opening,pool.active,stock) := by
  rw [CodeC10RoutedSwap.commitExact ok image outer routed allocated linked (by decide) rfl]
  rfl

example :
    let out := CodeC10RoutedSwap.commit router.file child.file context (env 2) (venue pool)
      72 edge dirty regs stock 0 .swap 300 1 278 allow opening
    out.1.balance 10 0 = 0 ∧ out.1.balance 11 0 = 278 ∧
    out.1.balance 10 2 = 0 ∧ out.1.balance 11 2 = 0 ∧
    out.1.balance 10 1 = 560 ∧ out.1.balance 11 1 = 631 ∧
    out.2.1 = 1 ∧ (out.2.2 0 true).pot = 1 ∧ (out.2.2 1 true).pot = 2 := by
  rw [CodeC10RoutedSwap.commitExact ok image outer routed allocated linked (by decide) rfl]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

example (h : FillHeap.Heap) (r : FillReader.Reg) :
    let a := CodeC10RoutedSwap.answer child.file (env 2) (venue pool) 72 edge h r stock
    (CodeC10RouteEval.stage router.file context a 0 .direct 300 1 279).map CodeRouteEval.Receipt.result =
      (CodeC10RouteEval.stage router.file context a 0 .base 300 1 279).map CodeRouteEval.Receipt.result :=
  CodeC10RoutedSwap.agreement ok image outer.pool routed allocated linked (by decide) rfl rfl
""", ROOT / "formal")

    def test_instruction_fixture_is_not_a_pool_certificate(self):
        from test_c10_flow import code, TRANSFER, RET
        build_lean_modules("SoraSwap.CodeC10Trace", "SoraSwap.CodeC10PoolKeys",
                           "SoraSwap.CodeC10PoolSwap")
        raw = code(TRANSFER, RET)
        owner = proof.POOL
        name = owner + ".main"
        images = proof.Images({owner: {"artifact_hex": raw.hex()}}, {owner: []})
        nodes = {name: proof.access.Function("kotoage", "assetOps", ["transfer"], [])}
        snap = SimpleNamespace(origins=lambda: {"burn": [], "mint": [], "register": [], "transfer": [name]})
        generic, _ = proof.instruction_projection(images, snap, nodes, [name])
        check_bundle(generic, ROOT / "formal")
        source, _ = proof.projection(images, snap, nodes, [name])
        self.assertIn("`poolImage", source)
        with self.assertRaisesRegex(ValueError, "Lean asset access check failed"):
            check_bundle(source, ROOT / "formal")

    def test_missing_pool(self):
        images = proof.Images({proof.EPOCH: {}}, {proof.EPOCH: []})
        with self.assertRaisesRegex(ValueError, "missing DLMM pool"):
            proof.verify(images, None, {}, [], ROOT)

    @unittest.skipUnless(os.environ.get("SORASWAP_C10_ARTIFACTS"), "no selected C10 artifacts")
    def test_compiled_pool(self):
        build_lean_modules("SoraSwap.CodeC10Trace", "SoraSwap.CodeC10PoolKeys",
                           "SoraSwap.CodeC10PoolSwap", "SoraSwap.CodeC10DlmmInvocation")
        snap = proof.Snapshot.read(ROOT)
        name = proof.POOL
        path = Path(os.environ["SORASWAP_C10_ARTIFACTS"]) / "dlmm/dlmm_pool.to"
        images = proof.Images({name: {"artifact_hex": path.read_bytes().hex()}}, {name: []})
        nodes = {k: v for k, v in proof.access.graph(snap).items() if k.startswith(name + ".")}
        roots = {op: [k for k in names if k in nodes] for op, names in snap.origins().items()}
        public = [f"{name}.{m}" for m in
                  proof.public_functions(snap.sources[ROOT / "contracts/dlmm/dlmm_pool.ko"])]
        source, _ = proof.projection(images, SimpleNamespace(origins=lambda: roots), nodes, public)
        for theorem in ("poolImage", "poolPrincipal", "poolArithmetic", "poolPosting",
                        "poolPrivacy", "poolReject", "poolKeys", "poolPlan", "poolQuote",
                        "poolOrder", "poolRollback", "poolSettlement"):
            self.assertIn("`" + theorem, source)
        check_bundle("import SoraSwap.CodeC10DlmmInvocation\n" + source + POOL_ADMISSION, ROOT / "formal")
        snap.verify_current(ROOT)


if __name__ == "__main__":
    unittest.main()
