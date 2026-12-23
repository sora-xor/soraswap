/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SharedStreamExamples
import SoraSwap.LabelShape

/-!
Synthetic data only. Changing every value while preserving repetitions
gives the same fresh view. Reusing a number for distinct values can
cause both kinds of incorrect preflight decision.
-/
namespace SoraSwap.LabelExamples

open SharedStream (summary)
open SharedCheckExamples (keys changing lengthOnly post small)
open LabelProjection (Atom Code atoms project compatible Collision)
open LabelShape (view after shape)
open PrivateLabels (add code)

def item (b : UInt8) : Atom := .request (small b).val
def sample (i : Nat) (b : UInt8) :=
  summary keys changing [.release i (small b).val true] [post i b]

theorem renamed :
    keys 0 ≠ keys 2 ∧ item 7 ≠ item 8 ∧
    CanonicalRequest.signed (changing 0) (small 7).val ≠
      CanonicalRequest.signed (changing 2) (small 8).val ∧
    view (sample 0 7) [item 7,item 7] = view (sample 2 8) [item 8,item 8] ∧
    view (sample 0 7) [item 7,item 7] =
      (⟨[.release 0 1 (some 2)],[some ⟨0,2,1⟩],true⟩,[2,2]) := by
  decide +kernel

theorem repetition :
    let a := sample 0 7
    let b := sample 2 8
    shape a = shape b ∧
    (view a [item 7,item 7]).1 = (view b [item 8,item 9]).1 ∧
    (view b [item 8,item 9]).2 = [2,3] ∧
    view a [item 7,item 7] ≠ view b [item 8,item 9] ∧
    ¬ PrivateLabels.Pattern (atoms a ++ [item 7,item 7]) (atoms b ++ [item 8,item 9]) := by
  dsimp only
  have different : view (sample 0 7) [item 7,item 7] ≠ view (sample 2 8) [item 8,item 9] := by
    decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,different,
    fun same => different (LabelShape.view_iff.mpr ⟨by decide +kernel,same⟩)⟩

/-- Both checks pass. Reusing the first profile's public key on the
    second release is nevertheless visible in the projected summary. -/
def pair (i : Nat) := summary keys changing
  [.release 0 (small 7).val true,.release i (small 8).val true] [post 0 7]

theorem repeated_key :
    shape (pair 1) = shape (pair 2) ∧
    SharedStream.check (pair 1) = true ∧ SharedStream.check (pair 2) = true ∧
    (view (pair 1) []).1 ≠ (view (pair 2) []).1 := by
  decide +kernel

theorem remembered :
    after [item 7] (sample 0 7) [] = after [item 8] (sample 2 8) [] ∧
    after [item 7] (sample 0 7) [] ≠ after [item 9] (sample 2 8) [] := by
  decide +kernel

def bad : Code := fun _ => 0

def payment := summary keys lengthOnly [] [post 0 7]
def outsider := summary (n := 2) keys lengthOnly [.exposure 2] []
def changed := summary (n := 2) keys lengthOnly [.release 1 (small 8).val true] []

/-- A different profile exposes an unrelated credential. -/
theorem false_rejection :
    SharedStream.compatible payment outsider = true ∧
    compatible (project bad payment) (project bad outsider) = false ∧
    Collision bad (atoms payment ++ atoms outsider) := by
  exact ⟨by decide +kernel,by decide +kernel,LabelProjection.conflict (by decide +kernel)⟩

/-- The toy hash gives different requests the same signed bytes. The
    real comparison distinguishes their bodies. A constant label cannot. -/
theorem false_acceptance :
    SharedStream.compatible payment changed = false ∧
    compatible (project bad payment) (project bad changed) = true ∧
    Collision bad (atoms payment ++ atoms changed) := by
  exact ⟨by decide +kernel,by decide +kernel,LabelProjection.conflict (by decide +kernel)⟩

theorem shared_book :
    let f := code (add [] (atoms payment ++ atoms outsider ++ atoms changed))
    compatible (project f payment) (project f outsider) = true ∧
    compatible (project f payment) (project f changed) = false := by
  decide +kernel

end SoraSwap.LabelExamples
