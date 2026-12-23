# SPDX-License-Identifier: Apache-2.0
"""Bind the published payload and the actual child argument tape to one swap."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_c10 as proof
from check_asset_access import check_bundle


class DlmmInvocation(unittest.TestCase):
    def test_generation(self):
        src = proof.dlmm_invocation()
        self.assertIn("CodeC10DlmmInvocation.bound byteControl dlmmPrograms childSchemas linkedChain dlmmPayout", src)
        self.assertIn("`dlmmInvocation", src)
        self.assertIn("CodeC10DlmmJournal.bound dlmmInvocation", src)
        self.assertIn("`dlmmJournal", src)

    def test_binding(self):
        build_lean_modules("SoraSwap.CodeC10DlmmInvocation")
        check_bundle("""
import SoraSwap.CodeC10DlmmInvocation
open SoraSwap
open CodeC10DlmmInvocation
open CodeC10DlmmChild (Dispatch)
open CodeC10ChildLaunch (Registry admits)
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentHeap (copy fresh Output)
open CodeC10ArgumentStart (bank memory input)
open CodeC10ChildInstall (install restored)
open CodeC10ChildCapture (Tape)

set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 512
set_option autoImplicit false

variable (files : List CodeC10Policy.Loaded) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (resolve : Registry) (j : Invocation)
    (h : Dispatch) (side : Bool) (amount minimum : Nat)

-- A routed approval requires a live child. An asset-selected pool
-- approval cannot be upgraded to full fill or redirected to a child.
example (admit : admits files bundle j)
    (named : j.source.name = SwapIntent.Route.router.name) :
    choose files bundle table resolve j none side amount minimum true = none := by
  simp [choose,admit,named,SwapIntent.named,SwapIntent.Route.full,SwapIntent.Route.via,guard,failure]

example (admit : admits files bundle j)
    (named : j.source.name = SwapIntent.Route.pool.name) :
    choose files bundle table resolve j none side amount minimum true = none ∧
    choose files bundle table resolve j (some h) side amount minimum false = none := by
  simp [choose,admit,named,SwapIntent.named,SwapIntent.Route.full,SwapIntent.Route.via,guard,failure]

example (admit : admits files bundle j)
    (named : j.source.name = SwapIntent.Route.pool.name)
    (owner : j.image.file.owner = CodePoolABI.owner)
    (root : j.root = CodePoolBundle.root (CodeC10DlmmRelease.method side false)) :
    choose files bundle table resolve j none side amount minimum false = some j := by
  simp [choose,admit,named,owner,root,SwapIntent.named,SwapIntent.Route.full,SwapIntent.Route.via,guard]

-- Reject a different pool address before launching either guest,
-- even when the external registry uses the same owner for both.
example {n : Nat} {p : SignerTimeline.Population}
    (names : CodeC10DlmmLayout.Names) (manager : LiquidityPosted.Manager n)
    (s : LiquidityPosted.State n) (tag : StateRoot.Word)
    (fs : List CodeC10DlmmWitness.Evidence) (bs : List CodeC10DlmmSequence.Bundle)
    (ks : List StateCell.Codec) (os : List (DlmmVerify.Observation n))
    (c : ResponseTokens.Codecs) (keys : ClientEcho.Credentials)
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String)
    (src : CodeC10ReturnAccess.Source) (host : CodeC10DlmmPosting.Input n)
    (q : Query) (routed : q.dispatch = some h)
    (wrong : h.address ≠ manager.pool.poolAddress) :
    check files bundle table resolve names manager s tag fs bs ks os c keys es idle texts src host q =
      none := by
  simp [check,routed,wrong,guard,failure]

-- Even a plausible payout cannot compensate for a rejected host posting.
example {n : Nat} {p : SignerTimeline.Population}
    (names : CodeC10DlmmLayout.Names) (manager : LiquidityPosted.Manager n)
    (s : LiquidityPosted.State n) (tag : StateRoot.Word)
    (fs : List CodeC10DlmmWitness.Evidence) (bs : List CodeC10DlmmSequence.Bundle)
    (ks : List StateCell.Codec) (os : List (DlmmVerify.Observation n))
    (c : ResponseTokens.Codecs) (keys : ClientEcho.Credentials)
    (es : List (SignerTimeline.Event p)) (idle : List Nat) (texts : List String)
    (src : CodeC10ReturnAccess.Source) (host : CodeC10DlmmPosting.Input n)
    (q : Query)
    (refused : ∀ (codec : StateCell.Codec) (o : DlmmVerify.Observation n)
      (parent pool : Invocation),
      CodeC10DlmmPosting.post codec o.policy.resolve host parent pool q.dispatch o.posted.ops = none) :
    check files bundle table resolve names manager s tag fs bs ks os c keys es idle texts src host q =
      none := by
  cases success : check files bundle table resolve names manager s tag fs bs ks os c keys es idle texts src host q with
  | none => rfl
  | some raw =>
    simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at success
    obtain ⟨_,_,⟨_,_⟩,_,_,_,rest⟩ := success
    split at rest <;> try contradiction
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨o,_,codec,_,parent,_,pool,_,us,visits,paid,sent,_⟩ := rest
    have stopped := refused codec o parent pool
    rw [CodeC10DlmmPosting.post,visits,Option.bind_some,sent] at stopped
    contradiction

-- A direct invocation contributes no router bytes. A missing receipt
-- or an unrelated receipt cannot stand in for a real dispatch.
example (codec : StateCell.Codec) (src : CodeC10ReturnAccess.Source)
    (k : Invocation) (q : Query) (proof : CodeC10DlmmDelivery.Evidence) :
    receipt codec src j k {q with dispatch := none, delivery := none} amount = some [] ∧
    receipt codec src j k {q with dispatch := none, delivery := some proof} amount = none ∧
    receipt codec src j k {q with dispatch := some h, delivery := none} amount = none :=
  ⟨rfl,rfl,rfl⟩

-- A forwarded child cannot publish a different minimum or amount.
example {k : Invocation} {actual limit : Nat}
    (schemas : CodeC10ChildSchema.Verified files table)
    (chain : CodeC10Chain.Verified files bundle table)
    (read : CodeC10DlmmChild.arguments k = some (CodeC10DlmmChild.quantities actual limit))
    (changed : actual ≠ amount ∨ limit ≠ minimum) :
    CodeC10DlmmChild.child files bundle table resolve j h side amount minimum ≠ some k := by
  intro ok
  have paid := (CodeC10DlmmChild.checked schemas chain ok).2.2.1
  have agree := Option.some.inj (read.symm.trans paid)
  simp [CodeC10DlmmChild.quantities] at agree
  exact changed.elim (fun h => h agree.1) (fun h => h agree.2)

-- Two different installed quantities make a swapped argument order observable.
def tape : Tape := ⟨[⟨.quantity,25,0⟩,⟨.quantity,17,0⟩],none⟩
def old : CodeC10Region.Memory := fun _ => 0xa5
def regs : CodeC10ControlStep.Bank := fun _ => 77
def placed : Output :=
  ⟨⟨0x100000,0x2000ad⟩,
    copy (copy old 0x200000 (NumericFrame.envelope ⟨.quantity,25,0⟩))
      0x200058 (NumericFrame.envelope ⟨.quantity,17,0⟩),[0x200000,0x200058]⟩

example : install fresh old tape 1 = some placed := by rfl

theorem decoded : restored (bank placed 1 regs) (memory placed) 0 = some ⟨.quantity,25,0⟩ ∧
    restored (bank placed 1 regs) (memory placed) 1 = some ⟨.quantity,17,0⟩ := by decide +kernel

example (e : Seed) (f : CodeC10FrameAccess.Frame)
    (init : CodeC10Guest.setup e.ctx e.root (bank placed 1 regs) = some f) :
    CodeC10DlmmChild.arguments (input placed 1 regs e.source e.ctx e.root e.steps) =
      some (CodeC10DlmmChild.quantities (25 * 10^28) (17 * 10^28)) := by
  let u := CodeC10Guest.initial e.ctx e.root (bank placed 1 regs) (memory placed) f
  have step : CodeC10Guest.execute e.ctx e.root (bank placed 1 regs) (memory placed) 0 =
      some u := by rw [CodeC10Guest.execute,init]; rfl
  have eq (i : Nat) : restored (CodeC10Guest.current u) u.space.mem i =
      restored (bank placed 1 regs) (memory placed) i := rfl
  simp only [CodeC10DlmmChild.arguments,input,step,Option.bind_eq_bind,Option.bind_some,
    eq,decoded.1,decoded.2]
  decide +kernel

-- A matching request sent twice with conflicting payloads is unusable.
example {n : Nat} {p : SignerTimeline.Population} {k : Nat}
    {codec : StateCell.Codec} {e : Seed} {users : MultiSigner.Directory}
    {b : PostedHistory.Batch n} {es : List (SignerTimeline.Event p)}
    {first second : BrowserSubmission.Delivery (p.context k)}
    (tag : b.tag = some (k,first.sent.req))
    (one : SignerTimeline.Event.send k (.browser first) ∈ es)
    (two : SignerTimeline.Event.send k (.browser second) ∈ es)
    (same : first.sent.req = second.sent.req)
    (diff : first.exchange.localPayload ≠ second.exchange.localPayload) :
    CodeC10DlmmLaunch.start codec users e b es = none :=
  CodeC10DlmmLaunch.disagreement tag one rfl two same diff
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
