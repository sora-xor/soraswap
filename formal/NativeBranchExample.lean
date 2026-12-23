/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchReplay
import NativeSourceExample

/-! Signed reserve deposit, read with no choices. A single surplus
    choice must suppress the entire statement. -/
namespace SoraSwap.NativeBranchExample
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
open NativeSourceExample (hooks captured d)
open AssetAccess (Entry)
open AssetPath (Rule)
open PostedHistory (batch posted)
open BranchReader (statement)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function} {e : Entry}


def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out z,
    NativeRestart.Chain opening [pay] rows z ∧
    z.numeric.ledger.bal payer = none ∧ z.numeric.ledger.bal vault = some unit ∧
    z.numeric.ledger.supply payer.definition = unit ∧
    ∀ k v h f,
      let win := window k v h
      let env := evidence entries table fs (d e) word win (fun _ => none)
      let xs := history e delivery
      let ctx := SiteCandidates.forget env
      NativeBranchReplay.Result (d e) win env start xs m opening z out [budget unit] [] ∧
        NativeBranchCapture.events out = [[transfer]] ∧
        NativeBranchCapture.extract m ctx [(0,request)] out = some [] ∧
        NativeBranchBooks.payments win ctx [(0,request)] = some [[payment]] ∧
        BranchTape.replay ctx start [(0,request)] [] = some ([[payment]],output) ∧
        statement ctx f 0 7 unit [(0,request)] [] = some ⟨⟨unit,0⟩,0⟩ ∧
        statement ctx f 1 7 0 [(0,request)] [] = some ⟨⟨0,unit⟩,unit⟩ ∧
        (∀ i, statement ctx f 0 7 unit [(0,request)] [i] = none) ∧
        SharedSafety.Protected xs 0

theorem verified (paths : PathCounts.Checked entries table) (exampleProof : NativeReview.Reserve.Example entries table fs)
    (proof : NativeBranchReplay.Checked entries table fs) : Example entries table fs := by
  obtain ⟨e,member,name,out,_,each⟩ := exampleProof
  obtain ⟨z,exec,debited,credited,supply⟩ := NativePolicyExample.executed
  have chain := NativePhysical.fixed exec
  refine ⟨e,member,name,out,z,chain,debited,credited,supply,?_⟩
  intro k v h f win env xs ctx
  have same : MultiSigner.invocations xs = MultiSigner.invocations (PermitFunding.history e) :=
    Eq.trans (b := [(PermitFunding.request e).inv]) rfl rfl
  obtain ⟨tape,valid⟩ :=
    proof request.network users resolver word win [approval] start xs 369 encoding protect m
      opening [pay] rows z out [budget unit] ⟨CoverExecution.initialized config SignedFunding.backed,rfl⟩
      (fun _ _ _ _ _ => rfl) (fun _ => rfl) NativeFunding.matches_initial NativeFunding.safe
      (by rw [same]; exact NativeFunding.budget _) chain (captured name k v h (each v h).1)
      (fun _ => none) (hooks name)
  have zero : tape.length ≤ 0 := by
    refine Nat.le_trans valid.exact.bound ?_
    have bs : posted start xs = [batch (NativeOwnerPayment.request e (NativeOwnerPayment.accepted delivery))] := rfl
    rw [bs]
    change (List.filter (fun b : PostedHistory.Batch 2 => !BranchDirect.direct b.name)
      [batch (NativeOwnerPayment.request e (NativeOwnerPayment.accepted delivery))]).length ≤ 0
    rw [List.filter_cons,show (batch (NativeOwnerPayment.request e (NativeOwnerPayment.accepted delivery))).name =
      root from name]
    rw [show BranchDirect.direct root = true by decide +kernel]
    exact Nat.le_refl 0
  have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero zero)
  subst tape
  have final := (valid.cuts xs [] (List.append_nil _).symm).1
  rw [List.take_nil] at final
  have bill : NativeBranchReplay.Prefix env start xs xs [] := final
  refine ⟨valid,valid.aligned,valid.extracted,valid.books.mpr trivial,valid.exact.exact,
    bill.totals f 0 7,bill.totals f 1 7,?_,bill.key (0,request) List.mem_cons_self⟩
  intro i
  have width : BranchArchive.width ctx [(0,request)] = 0 := valid.exact.length.symm
  have counts : PathCounts.Checked ctx.entries ctx.table := by
    exact paths
  rw [BranchReader.equivalent counts]
  exact (BranchArchive.refused (e := ctx) (ks := [(0,request)]) (tape := [i])
    (by simp [width])).2.2 _ _ _

end SoraSwap.NativeBranchExample
