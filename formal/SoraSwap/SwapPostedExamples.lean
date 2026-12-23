/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapPosted
import SoraSwap.SwapContinuityExamples

/-!
Pass the two synthetic swaps through the committed-call projection. The
host refuses a direct swap on its second transfer, then admits a retry.
These fixtures check chronological replay for arbitrary populations.
They supply request tags and make no claim of browser authentication.
-/
namespace SoraSwap.SwapPostedExamples
open SwapContinuityExamples (opening market before current middle finish route swap
  policy sound first second)
open SwapIntentExamples (direct routed)
open AssetPermitExamples (network users resolve)
open PostedHistory (batch posted scan lookup lookup_iff)
open SwapPosted (Pool Fixed step Checked)
open MultiSigner (Step Call)
open SignerTimeline (Population)
open SwapIntent (Route)

def book : PostedHistory.Policy 3 := ⟨network,users,resolve,[routed "1",direct]⟩
def pool : Pool 3 :=
  ⟨market,"dlmm.dlmm_pool","dlmm.dlmm_router",2,before.pool.cfg,0,1,(policy current).venue⟩

def call (x : SwapContinuity.Item 3) (valid : CanonicalRequest.Valid x.request)
    (auth : Ledger.Admit 3) : Call 3 :=
  ⟨⟨⟨x.name,true,.assetOps,.write .transfer⟩,auth,x.ops⟩,some (x.key,⟨x.request,valid⟩)⟩

private theorem tagged (address method : String) (payload : Option String) :
    CanonicalRequest.Valid (AssetPermitExamples.request address method payload) := by
  refine ⟨rfl,?_,?_⟩
  · change (10 : UInt8) ∉ Submission.callPath
    decide +kernel
  · change ∀ b ∈ ([110] : List UInt8), 33 ≤ b.toNat ∧ b.toNat ≤ 126
    simp

def router := call route (tagged ..) AssetPermitQuotes.admit
def directCall := call swap (tagged ..) (fun _ op => decide (op.asset = 10 ∨ op.asset = 11))

def denied : Call 3 :=
  {directCall with inv := {directCall.inv with auth := fun _ op => decide (op.asset = 10)}}

def calls (pop : Population) : List (Step pop 3) :=
  [.invoke router,.invoke denied,.invoke directCall]

theorem rolled_back (pop : Population) :
    (∃ u, Ledger.run denied.inv.auth middle.ledger (swap.ops.take 1) = some u ∧
      Ledger.run denied.inv.auth u (swap.ops.drop 1) = none) ∧
    Ledger.commit denied.inv.auth middle.ledger denied.inv.ops = middle.ledger ∧
    posted opening.ledger (calls pop) = [batch router,batch directCall] := by
  exact ⟨⟨_,rfl,rfl⟩,rfl,rfl⟩

private theorem router_lookup : lookup book (batch router) = some (routed "1") := by
  obtain ⟨a,_,_,h,_⟩ := SwapContinuity.step_iff.mp (first current)
  have eq := h.issued.unique (b := routed "1") (.head _) rfl rfl
  subst a
  exact lookup_iff.mpr ⟨_,_,rfl,rfl,h.issued⟩

private theorem direct_lookup : lookup book (batch directCall) = some direct := by
  obtain ⟨a,_,_,h,_⟩ := SwapContinuity.step_iff.mp second
  have eq := h.issued.unique (b := direct) (.tail _ (.head _)) rfl rfl
  subst a
  exact lookup_iff.mpr ⟨_,_,rfl,rfl,h.issued⟩

private theorem atRouter (p : Pool 3) :
    step book p opening (batch router) =
      if Fixed p .router (routed "1").ticket then
        SwapContinuity.step (p.policy book) opening route else none := by
  rw [step,router_lookup]
  rfl

private theorem atPool (p : Pool 3) :
    step book p middle (batch directCall) =
      if Fixed p .pool direct.ticket then SwapContinuity.step (p.policy book) middle swap
      else none := by
  rw [step,direct_lookup]
  rfl

def replay (pop : Population) (p : Pool 3) :=
  scan (step book p) opening (posted opening.ledger (calls pop))

private theorem afterRouter (pop : Population) (p : Pool 3)
    (fixed : Fixed p .router (routed "1").ticket) (same : p.policy book = policy current) :
    replay pop p = step book p middle (batch directCall) := by
  rw [replay,(rolled_back pop).2.2,scan,atRouter,ite_eq_left fixed,same,first]
  simp only [Option.bind_some,scan]
  cases step book p middle (batch directCall) <;> rfl

theorem accepted (pop : Population) :
    replay pop pool = some finish ∧ Checked book pool opening (calls pop) finish ∧
    MultiSigner.ledger opening.ledger (calls pop) = finish.ledger := by
  have ok : replay pop pool = some finish := by
    rw [afterRouter pop pool (by decide +kernel) rfl,atPool,ite_eq_left (by decide +kernel)]
    exact second
  have checked : Checked book pool opening (calls pop) finish := SwapPosted.verified sound ok
  exact ⟨ok,checked,checked.closing.2.2.symm⟩

def fee : Pool 3 := {pool with terms := {pool.terms with fee := 1,valid := by decide}}
def wrongAddress : Pool 3 := {pool with poolAddress := "other"}

/-- The venue provider and the recorded instructions are unchanged. The
    fee mismatch fails at the router. Only the direct ticket uses the
    second address, so that mismatch fails after the routed swap. -/
theorem rejected (pop : Population) :
    replay pop fee = none ∧ replay pop {pool with limit := 2} = none ∧
    step book wrongAddress opening (batch router) = some middle ∧
    replay pop wrongAddress = none := by
  repeat' apply And.intro
  · rw [replay,(rolled_back pop).2.2,scan,atRouter,ite_eq_right (by decide +kernel)]
    rfl
  · rw [replay,(rolled_back pop).2.2,scan,atRouter,ite_eq_right (by decide +kernel)]
    rfl
  · rw [atRouter,ite_eq_left (by decide +kernel)]
    exact first current
  · rw [afterRouter pop wrongAddress (by decide +kernel) rfl,atPool,ite_eq_right (by decide +kernel)]

end SoraSwap.SwapPostedExamples
