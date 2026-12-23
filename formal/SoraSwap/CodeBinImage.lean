/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinBundle
import SoraSwap.CodeBinPrograms
import SoraSwap.CodeBinPrice

/-!
The quote and its inlined price are recovered from the same file.
The full result, including all rejections and zero quotes, agrees with
the source projection on every decoded argument tuple and stable host.
-/
namespace SoraSwap.CodeBinImage
open CodeBinEval (Arguments Host query)
open CodeBinBundle (Checked Bound Bundle)
open CodeImage (File)
open CodePolicy (Loaded)
open CodeRouteRecord (callable)
open RouteBinQuote (quoteBin)
open SwapArithmetic.Projection (offer inputTick)
open AssetAccess (Entry)

def run (f : File) (e : Host) (a : Arguments) :=
  CodeBinEval.run f (CodeBinPrice.run f) e a

variable {f : File} {files : List Loaded} {bundle : List Entry}

theorem refines (image : Checked f) (e : Host) (a : Arguments) :
    run f e a = quoteBin (query e a) :=
  CodeBinPrograms.refines image.quoteBody image.route (CodeBinPrice.refines image.loop) e a

theorem exact (image : Checked f) (e : Host) (a : Arguments) (paid : Nat) :
    run f e a = some paid ↔
      ∃ c b, RouteBinQuote.request c b a.binId a.binStep a.amount = query e a ∧
        BinPrice.price a.binId a.binStep = some b.price ∧
        0 < a.amount ∧ inputTick c ∣ a.amount ∧ (offer c b a.amount).2 = paid := by
  rw [refines image]
  exact RouteBinQuote.exact _ _

structure Correct (x : Loaded) : Prop where
  router : x.file.owner = CodeSwap.owner
  entry : ("quote_bin",2752) ∈ CodeHeader.entries (CodeImage.header x.file)
  abi : callable x.file CodeBinMachine.entry CodeBinTable.params [[5,2]] = true
  readOnly : ∀ id ∈ CodeImage.subjects, ¬ CodeFlow.Possible (CodeImage.text x.file) 688 id
  agrees : ∀ e a, run x.file e a = quoteBin (query e a)

theorem correct {x : Loaded} (image : Bound x) : Correct x := by
  obtain ⟨member,no⟩ := CodeBinTable.header image.named
  exact ⟨image.router,member,(Bool.and_eq_true_iff.mp image.quoteBody.abi).1,
    no,refines image.toChecked⟩

def Verified (files : List Loaded) (bundle : List Entry) :=
  (∃ x ∈ files, Correct x) ∧ (∀ x ∈ files, x.file.owner = CodeSwap.owner → Correct x) ∧
    CodeRouteBundle.matchesRole bundle CodeBinBundle.role

theorem verified (images : Bundle files bundle) : Verified files bundle := by
  obtain ⟨x,mem,bound⟩ := images.present
  exact ⟨⟨x,mem,correct bound⟩,fun y h owner => correct (images.all y h owner),images.access⟩

end SoraSwap.CodeBinImage
