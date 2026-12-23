/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchProof
import NativeBranchExample

/-! The signed reserve transfer can be read from the native ledger log
without a call boundary or a rank. Test both wallets and a repeated
principal event against the very same checked request. -/
namespace SoraSwap.NativeBranchStreamExample
open NativeBranchStream (log flat recover rank)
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

set_option maxRecDepth 8192
set_option exponentiation.threshold 512
set_option maxHeartbeats 1500000

variable {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function} {e : Entry}

def Example (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∃ e ∈ entries, e.name = root ∧ ∃ out z,
    NativeRestart.Chain opening [pay] rows z ∧
    z.numeric.ledger.bal payer = none ∧ z.numeric.ledger.bal vault = some unit ∧
    z.numeric.ledger.supply payer.definition = unit ∧
    ∀ k v h,
      let win := window k v h
      let env := evidence entries table fs (d e) word win (fun _ => none)
      let xs := history e delivery
      let ctx := SiteCandidates.forget env
      NativeBranchProof.Result (d e) win env start xs m opening z out [budget unit] [] [] ∧
        flat out = [transfer] ∧
        rank m ctx [(0,request)] out = some [] ∧
        recover m ctx [(0,request)] (log out) = some [payment] ∧
        NativeBranchStream.read m ctx [(0,request)] (log out) [] = some [[payment]] ∧
        BranchBalances.apply m.event ctx [(0,request)] (flat out) start = some output ∧
        BranchBalances.statement m.event ctx [(0,request)] (flat out) 0 7 unit =
          some ⟨⟨unit,0⟩,0⟩ ∧
        BranchBalances.statement m.event ctx [(0,request)] (flat out) 1 7 0 =
          some ⟨⟨0,unit⟩,unit⟩ ∧
        (∀ i, NativeBranchStream.read m ctx [(0,request)] (log out) [i] = none) ∧
        recover m ctx [(0,request)] (log out ++ [transfer]) = none ∧
        SharedSafety.Protected xs 0

theorem verified (previous : NativeBranchExample.Example entries table fs) :
    Example entries table fs := by
  obtain ⟨e,mem,name,out,z,chain,payerEq,vaultEq,supply,cases⟩ := previous
  refine ⟨e,mem,name,out,z,chain,payerEq,vaultEq,supply,?_⟩
  intro k v h win env xs ctx
  let fallback : RequestBook.Ticket → SourceScope.Defaults 2 := fun key =>
    let t : AssetIntent.Ticket := ⟨key.1,key.2,"","","",⟨"",[]⟩,[]⟩
    ⟨win.venue t,win.basket t⟩
  obtain ⟨valid,_,_,_,_,_,_,_,secure⟩ := cases k v h fallback
  obtain ⟨code,new⟩ := NativeBranchProof.attach valid
  have short : code.length ≤ 0 := new.certificate.length
  have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero short)
  subst code
  have proof := new.certificate
  have flatEq : flat out = [transfer] := NativeBranchStream.ordered valid
  refine ⟨new,flatEq,proof.extracted,proof.movements,proof.recovered,proof.closing,
    proof.statement 0 7,proof.statement 1 7,?_,?_,secure⟩
  · intro i
    cases hit : NativeBranchStream.read m ctx [(0,request)] (log out) [i] with
    | none => rfl
    | some hs =>
      have size := BranchPartition.bound hit
      have no : BranchArchive.width ctx [(0,request)] = 0 := valid.exact.length.symm
      rw [no] at size
      exact False.elim (Nat.not_succ_le_zero _ size)
  · cases hit : recover m ctx [(0,request)] (log out ++ [transfer]) with
    | none => rfl
    | some ops =>
      obtain ⟨hs,matchAll,_⟩ := (BranchBalances.operations_iff (NativeOperationOrder.event m)).mp hit
      obtain ⟨⟨tape,replayed⟩,projected⟩ := BranchPartition.original.mp matchAll
      have small := (BranchTape.size replayed).1
      have no : BranchArchive.width ctx [(0,request)] = 0 := valid.exact.length.symm
      rw [show BranchIndex.cost (BranchTape.rows ctx [(0,request)]) = 0 from no] at small
      cases List.eq_nil_of_length_eq_zero small
      have one : BranchTape.read ctx [(0,request)] [] = some [[payment]] :=
        (BranchTape.replay_iff.mp valid.exact.exact).1
      cases Option.some.inj (one.symm.trans replayed)
      rw [List.filter_append,show (log out).filter NativePhysicalTrace.relevant =
        [transfer] from flatEq] at projected
      have bad := congrArg List.length projected
      change 1 = 2 at bad
      contradiction

end SoraSwap.NativeBranchStreamExample

