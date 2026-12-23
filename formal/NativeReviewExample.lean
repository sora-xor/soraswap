/- SPDX-License-Identifier: Apache-2.0 -/
import NativeReview
import NativeIntentExample

/-! Exercise the joint checks on the browser funding example with the
    exact public-to-helper edge and amount parameter. -/
namespace SoraSwap.NativeReview.Reserve
open NativeIntent.Reserve (approval request resolver compiled ticket)
open SignedFunding (root)
open NativeOwnerPayment (users encoding protect)
open NativeDisclosureExample (receipt)
open NativeCompact.Reserve (other exposed)
open NativeScaleExamples (m)
open PermitFunding (people payment)
open AssetPath (Rule Site)
open AssetSignatures (all)

def leg : Site := ⟨["cover.policy_manager.move_asset#0",root],0,.transfer⟩
def word (_ : AssetIntent.Ticket) := [leg]

def available (table : List Rule) (fs : List AssetBinding.Function) :=
  table.any (fun r => decide (r.entry.name = root) &&
    AssetPath.accepts id r.entry.name r.body [leg]) &&
    AssetAlignment.align fs resolver ticket [leg] [payment]

variable {table : List Rule} {fs : List AssetBinding.Function}

theorem gate (ready : available table fs = true) :
    AssetAlignment.review request.network users all resolver table fs word approval = true := by
  simp only [AssetAlignment.review,compiled,Option.any_some]
  exact ready

theorem kept {x : NativeDisclosure.Receipt 2} (p : AssetPermit.Approval 2 → Bool)
    (ok : p approval = true) :
    (NativeIntentFocus.select x.notices [approval]).all p = true := by
  apply List.all_eq_true.mpr
  intro a mem
  cases List.mem_singleton.mp (NativeIntentFocus.membership.mp mem).1
  exact ok

def run (table : List Rule) (fs : List AssetBinding.Function)
    (venue : AssetIntent.Ticket → SwapIntent.Venue 2) (hub : AssetIntent.Ticket → N3xIntent.Snapshot 2)
    (chain : UInt16) (x : NativeDisclosure.Receipt 2) :=
  audit table fs true (NativeDisclosure.verifier people) request.network users resolver word
    venue hub [approval] chain encoding protect m x

theorem same (ready : available table fs = true)
    (venue : AssetIntent.Ticket → SwapIntent.Venue 2) (hub : AssetIntent.Ticket → N3xIntent.Snapshot 2)
    (chain : UInt16) (x : NativeDisclosure.Receipt 2) (out : NativeCompact.Record) :
    run table fs venue hub chain x = some out ↔
      NativeIntent.Reserve.run table chain x = some out := by
  have paths := kept (x := x) _ (gate ready)
  have basket := kept (x := x) (N3xIntent.review request.network users all resolver hub)
    (by rw [N3xIntent.review]; rfl)
  have pool := kept (x := x) (SwapIntent.review request.network users all resolver venue)
    (by rw [SwapIntent.review]; rfl)
  simp only [run,audit,paths,basket,Bool.true_and,ite_true,NativeSwapIntent.accepted,pool,true_and]
  rfl

def Example (entries : List AssetAccess.Entry) (table : List Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out,
    NativeCompact.inspect table out = true ∧
    ∀ venue hub,
      run table fs venue hub 369 (receipt e) = some out ∧
      (∀ r, run table fs venue hub 369 (other r (receipt e)) = some out) ∧
      run table fs venue hub 369 (exposed (receipt e)) = none ∧
      ∀ chain, chain ≠ 369 → run table fs venue hub chain (receipt e) = none

theorem accepted_payment {entries : List AssetAccess.Entry}
    (ex : NativeIntent.Reserve.Example entries table)
    (ready : available table fs = true) : Example entries table fs := by
  obtain ⟨e,mem,name,_,out,made,extra,denied,wrong,inspected,_⟩ := ex
  refine ⟨e,mem,name,out,inspected,?_⟩
  intro venue hub
  refine ⟨(same ready ..).mpr made,fun r => (same ready ..).mpr (extra r),?_,?_⟩
  · cases h : run table fs venue hub 369 (exposed (receipt e)) with
    | none => rfl
    | some =>
      have bad := (same ready ..).mp h
      cases denied.symm.trans bad
  · intro chain bad
    cases h : run table fs venue hub chain (receipt e) with
    | none => rfl
    | some =>
      have impossible := (same ready ..).mp h
      cases (wrong _ bad).symm.trans impossible

end SoraSwap.NativeReview.Reserve
