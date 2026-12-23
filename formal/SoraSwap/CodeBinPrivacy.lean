/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinReplay

/-!
For a fixed query the only host observations of the extracted view
that affect its returned quantity or rejection are the two effective
asset ticks. Asset IDs, scratch memory, unrelated state and even the
presence of an explicit default scale can differ. This says nothing
about timing, transport, state-read logs or the public arguments.
-/
namespace SoraSwap.CodeBinPrivacy
open CodeBinEval (Host Arguments)
open CodeBinBundle (Checked)
open CodeImage (File)
open CodeBinWalk (walk)
open SwapExecution (Pool)
open Privacy (Secrets)

def asset (e : Host) (key : Nat) :=
  (e.definition (e.field key)).map SwapArithmetic.Projection.tick

def visible (e : Host) := (asset e 14,asset e 15)

variable {f g : File} {e other : Host}

theorem rounded (e : Host) (a : Arguments) (p : CodeBinEval.Price) (base : Bool) :
    CodeBinPrograms.rounded e a p base = (asset e (if base then 14 else 15)).bind fun x =>
      (asset e (if base then 15 else 14)).bind fun y =>
        CodeBinPrograms.result a base p x y := by
  unfold CodeBinPrograms.rounded asset
  cases e.definition (e.field (if base then 14 else 15)) <;>
    cases e.definition (e.field (if base then 15 else 14)) <;> rfl

theorem response (left : Checked f) (right : Checked g) (same : visible e = visible other)
    (a : Arguments) : CodeBinImage.run f e a = CodeBinImage.run g other a := by
  have reply (file : File) (ok : Checked file) (env : Host) :
      CodeBinImage.run file env a = CodeBinPrograms.reply env a BinPrice.price := by
    rw [CodeBinImage.refines ok,CodeBinPrograms.projected]
  obtain ⟨first,second⟩ := Prod.mk.inj same
  rw [reply f left,reply g right]
  simp only [CodeBinPrograms.reply,rounded,Bool.false_eq_true,ite_false,ite_true,first,second]

theorem hidden (files : Secrets → File) (valid : ∀ s, Checked (files s)) (host : Secrets → Host)
    (same : ∀ k j, visible (host k) = visible (host j)) (a : Arguments) :
    ∀ k j, CodeBinImage.run (files k) (host k) a = CodeBinImage.run (files j) (host j) a :=
  fun k j => response (valid k) (valid j) (same k j) a

theorem interval (left : Checked f) (right : Checked g) (same : visible e = visible other)
    (p : Pool) (step : Int) (fuel : Nat) (ks : List Int) (amount : Nat) :
    walk f e p step fuel ks amount = walk g other p step fuel ks amount := by
  induction fuel generalizing ks amount with
  | zero => rfl
  | succ fuel ih =>
    cases ks with
    | nil => rfl
    | cons k ks =>
      simp only [walk,CodeBinOffer.read,response left right same,ih]

theorem replay (left : Checked f) (right : Checked g) (same : visible e = visible other)
    (p : Pool) (step : Int) (amount : Nat) :
    CodeBinReplay.simulate f e p step amount = CodeBinReplay.simulate g other p step amount := by
  simp only [CodeBinReplay.simulate,interval left right same]

theorem identical (left : Checked f) (right : Checked g) (same : visible e = visible other)
    (p : Pool) (step : Int) (amount minimum : Nat) (full : Bool) :
    CodeBinReplay.run f e p step amount minimum full =
      CodeBinReplay.run g other p step amount minimum full := by
  rw [CodeBinReplay.run,CodeBinReplay.run,replay left right same]

end SoraSwap.CodeBinPrivacy
