/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSourceReplay
import NativeSharedExample

/-! A signed cover reserve deposit moves one unit through the native
    payment fixture. Recover the same payment and both wallet statements
    from the individual request projection. -/
namespace SoraSwap.NativeSourceExample
open NativeIntent.Reserve (approval request resolver)
open NativeReview.Reserve (word)
open NativeOwnerPayment (users encoding protect history)
open NativeOwnerDelivery (delivery)
open NativeDisclosure (verifier)
open NativeDisclosureExample (receipt)
open NativeScaleExamples (m)
open SignedFunding (config start output root unit)
open PermitFunding (people payment)
open NativeDirectory.Reserve (window passed)
open NativeSharedExample (guard limits budget)
open NativePolicyExample (opening pay rows)
open NativeFunding (payer vault transfer)
open NativeCompact (Record)
open NativeSourceReview (policy evidence)
open NativeSourceReplay (Result)
open AssetAccess (Entry)
open AssetPath (Rule)
open PostedHistory (batch posted)
open SourceStatement (statement)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function} {e : Entry}

def d (e : Entry) := policy request.network users resolver [approval] start (history e delivery)

theorem hooks (name : e.name = root) :
    (posted start (history e delivery)).all (HookEvidence.check (d e) (fun _ => none)) = true := by
  let x := NativeOwnerPayment.request e (NativeOwnerPayment.accepted delivery)
  have bs : posted start (history e delivery) = [batch x] := rfl
  have eq : (batch x).name = root := name
  rw [bs,List.all_cons,HookEvidence.check,eq]
  rfl

theorem operations (e : Entry) :
    (posted start (history e delivery)).flatMap PostedHistory.Batch.ops = [payment] :=
  rfl

theorem captured (name : e.name = root) {out : Record}
    (k : CoverExecution.Controls 2) (v : AssetIntent.Ticket → SwapIntent.Venue 2)
    (h : AssetIntent.Ticket → N3xIntent.Snapshot 2)
    (made : NativeReview.Reserve.run table fs v h 369 (receipt e) = some out) :
    NativeShared.constrained table fs true (verifier people) request.network users resolver word
      (window k v h) [approval] 369 encoding protect m [budget unit] (receipt e) = some out := by
  have valid := (limits e unit).mpr (Nat.le_refl _)
  rw [NativeShared.constrained,List.all_cons,valid,List.all_nil,
    ite_eq_left (show (true && true) = true from rfl),NativeShared.audit,ite_eq_left (guard e).1,
    NativeContinuity.audit]
  exact (ite_eq_left (passed name k v h).1).trans made

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out z,
    NativeRestart.Chain opening [pay] rows z ∧
    z.numeric.ledger.bal payer = none ∧ z.numeric.ledger.bal vault = some unit ∧
    z.numeric.ledger.supply payer.definition = unit ∧
    ∀ k v h f,
      let win := window k v h
      let env := evidence entries table fs (d e) word win (fun _ => none)
      let view := SourcePrivate.isolate env f
      let xs := history e delivery
      Result (d e) win view start xs m opening z out [budget unit] ∧
        SourcePrivate.run view start [(0,request)] = some output ∧
        statement view start xs 0 7 = some ⟨⟨unit,0⟩,0⟩ ∧
        statement view start xs 1 7 = some ⟨⟨0,unit⟩,unit⟩ ∧
        SharedSafety.Protected xs 0 ∧
        (NativeEffects.trace (NativeSlice.rows out.groups)).filter NativePhysicalTrace.relevant = [transfer]

theorem verified (exampleProof : NativeReview.Reserve.Example entries table fs)
    (proof : NativeSourceReplay.Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,member,name,out,_,each⟩ := exampleProof
  obtain ⟨z,exec,debited,credited,supply⟩ := NativePolicyExample.executed
  have chain := NativePhysical.fixed exec
  refine ⟨e,member,name,out,z,chain,debited,credited,supply,?_⟩
  intro k v h f win env view xs
  have same : MultiSigner.invocations xs = MultiSigner.invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  have valid : Result (d e) win view start xs m opening z out [budget unit] :=
    proof request.network users resolver word win [approval] start xs 369 encoding protect m
      opening [pay] rows z out [budget unit] ⟨CoverExecution.initialized config SignedFunding.backed,rfl⟩
      (fun _ _ _ _ _ => rfl) (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe
      (by rw [same]; exact NativeFunding.budget _) chain (captured name k v h (each v h).1)
      (fun _ => none) (hooks name) f
  have full := valid.verified xs [] (List.append_nil _).symm
  have keys : SourceReplay.requests start xs = [(0,request)] := rfl
  have hit : (0,request) ∈ SourceReplay.requests start xs := by rw [keys]; exact List.mem_cons_self
  have paid : (posted start xs).flatMap PostedHistory.Batch.ops = [payment] := operations e
  refine ⟨valid,?_,?_,?_,full.secret hit,?_⟩
  · rw [← keys,full.localReplay.closing]; rfl
  · rw [SourceStatement.postedSummary full.localReplay,paid]; rfl
  · rw [SourceStatement.postedSummary full.localReplay,paid]; rfl
  rw [valid.physical.ordered _ valid.physical.batches,paid]; rfl

end SoraSwap.NativeSourceExample
