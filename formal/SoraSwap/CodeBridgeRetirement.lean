/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeRetirementBatch
import SoraSwap.CodeBridgeReconcile

/-! Execute the local side using the selected bridge image. Only an
already authenticated SCCP history can justify the supplied payouts. -/
namespace SoraSwap.CodeBridgeRetirement
open BridgeRetirement (Book Permit Item Trace step run review)
open CodeBridgeSelect (Encoding)
open CodePolicy (Loaded)
open Settlement (Registry)
open BridgeClaims (units)
variable {n : Nat} {c : Registry n} {xor : Ledger.Asset} {s t : Book n}
  {p : Permit n} {x : Item n} {ps : List (Permit n)} {xs : List (Item n)}
  {g : Loaded} {z : Encoding}

theorem implementation (ok : CodeBridgeImage.Checked g) :
    CodeBridgeCommit.execute g.file z c = Settlement.settle c := by
  funext controls auth cash call
  exact CodeBridgeCommit.posted ok

theorem evidence (ok : CodeBridgeImage.Checked g)
    (pass : step (CodeBridgeCommit.execute g.file z c) c xor s p x = some t) :
    CodeBridgeReconcile.reconcile g.file z c x.controls x.auth s.cash x.call
      ⟨p.message,xor,units p.payout⟩ = true ∧
    CodeBridgeCommit.run g.file z c x.controls x.auth s.cash x.call = some (t.cash,none) := by
  obtain ⟨matched,_,applied,checked,_⟩ := BridgeRetirement.accepted.mp pass
  obtain ⟨same,_,id,_,key,asset,home,_,_,incoming⟩ := BridgeRetirement.assigned_iff.mp matched
  rw [key] at asset home
  refine ⟨(CodeBridgeReconcile.accepted ok).mpr
    ⟨id.symm,asset,home,t.cash,applied,by simpa only [same] using checked⟩,?_⟩
  simpa [CodeBridgePlan.result,Settlement.Call.outgoing,incoming] using (CodeBridgeCommit.applied ok applied).2.2.2.2

theorem exactReview (ok : CodeBridgeImage.Checked g) :
    review (CodeBridgeCommit.execute g.file z c) c xor s ps xs =
      review (Settlement.settle c) c xor s ps xs := by
  rw [implementation ok]

theorem prefixes (ok : CodeBridgeImage.Checked g)
    (pass : review (CodeBridgeCommit.execute g.file z c) c xor s ps xs = (t,true)) (i : Nat) :
    ∃ u, Trace c xor s (ps.take i) (xs.take i) u ∧ Trace c xor u (ps.drop i) (xs.drop i) t := by
  rw [exactReview ok] at pass
  exact BridgeRetirement.cut (BridgeRetirement.reviewed.mp pass) i

def Certified (files : List Loaded) :=
  ∀ g ∈ files, g.file.owner = CodeBridgeBlocks.owner →
    ∀ (n : Nat) (z : Encoding) (c : Registry n) (xor : Ledger.Asset)
      (s t : Book n) (ps : List (Permit n)) (xs : List (Item n)),
      let execute := CodeBridgeCommit.execute g.file z c
      review execute c xor s ps xs = review (Settlement.settle c) c xor s ps xs ∧
      (review execute c xor s ps xs = (t,true) →
        Trace c xor s ps xs t ∧ ∀ i, ∃ u,
          Trace c xor s (ps.take i) (xs.take i) u ∧ Trace c xor u (ps.drop i) (xs.drop i) t) ∧
      (review execute c xor s ps xs = (t,false) → t = s ∧ run execute c xor s ps xs = none)

theorem verified {files : List Loaded} {entries : List AssetAccess.Entry}
    (images : CodeBridgeImage.Bundle files entries) : Certified files := by
  intro f member owner n z c coin s t ps xs
  have ok := images.all f member owner
  refine ⟨exactReview ok,fun pass => ⟨?_,prefixes ok pass⟩,BridgeRetirement.refused.mp⟩
  have same := (exactReview ok).symm.trans pass
  exact BridgeRetirement.trace (BridgeRetirement.reviewed.mp same)

end SoraSwap.CodeBridgeRetirement
