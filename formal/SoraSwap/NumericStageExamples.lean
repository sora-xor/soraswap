/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10InputErase
import SoraSwap.CodeC10InputChecks
import SoraSwap.CodeC10NumericAsset
import SoraSwap.CodeC10NumericPrivacy

/-! Synthetic numeric boundary cases. Invalid decimal and sign
examples have freshly computed size and checksum fields. -/
namespace SoraSwap.NumericStageExamples
open NumericScalar (Kind Scalar Valid)
open NumericFrame (frame envelope)
open NumericStage (decode observed)
open CodeC10InputRecord (encode)
open NoritoChecksum (Bytes)
set_option maxRecDepth 16384
set_option exponentiation.threshold 512
set_option maxHeartbeats 4000000

def stored : Scalar := ⟨.quantity,125,2⟩
def zero : Scalar := ⟨.integer,0,0⟩
def minus : Scalar := ⟨.decimal,-(2^64+3),28⟩

theorem success :
    decode .quantity (frame stored) = some stored ∧
    decode .integer (frame zero) = some zero ∧
    decode .decimal (frame minus) = some minus := by
  decide +kernel

theorem observers :
    observed (· == 6) (fun n d => n == 1 && d == 2) .quantity (frame stored) = some stored ∧
    observed (· == 5) (fun _ _ => true) .quantity (frame stored) = none ∧
    observed (fun _ => true) (fun _ _ => false) .quantity (frame stored) = none ∧
    observed (· == 4) (fun _ _ => false) .integer (frame zero) = some zero := by
  decide +kernel

def sample (k : Kind) (bs : Bytes) := NumericFrame.header k bs ++ bs

theorem malformed :
    decode .integer (sample .integer [1,0,0,0,0]) = none ∧
    decode .integer (sample .integer [2,0,0,0,255,255]) = none ∧
    decode .decimal (sample .decimal [1,0,0,0,10,1]) = none ∧
    decode .decimal (sample .decimal [0,0,0,0,1]) = none ∧
    decode .quantity (sample .quantity [1,0,0,0,255,0]) = none ∧
    decode .quantity (sample .quantity [1,0,0,0,1,29]) = none ∧
    decode .quantity (sample .quantity [1,0,0,0,125,2,0]) = none := by
  decide +kernel

theorem transport :
    NumericPrivate.select [[],encode stored] 1 2 = some stored ∧
    NumericPrivate.select [[],encode stored] 0 2 = none ∧
    NumericPrivate.select [[],encode stored] 1 1 = none ∧
    NumericPrivate.select [[],encode stored] 2 2 = none ∧
    NumericPrivate.decode .quantity (encode stored ++ [0]) = none := by
  decide +kernel

theorem quantity {bs : Bytes} :
    CodeC10NumericAsset.Amount bs (125 * 10^26) ↔ bs = envelope stored := by
  have value : CodeC10NumericAsset.Amount (envelope stored) (125 * 10^26) :=
    ⟨stored,NumericPointer.exact.mpr ⟨(NumericStage.exact.mp success.1).1,rfl⟩,rfl,by decide⟩
  exact ⟨fun ok => CodeC10NumericAsset.unique ok value,fun eq => eq.symm ▸ value⟩

open CodeC10InputChecks (pair first reset second)
open CodeC10InputReads (viewed)
open CodeC10InputErase (erase)

def runPair := CodeC10InputChecks.sample pair

theorem locations :
    viewed (runPair 4107 [first,reset,second]) = [0,1] ∧
    viewed (runPair 4106 [first,reset,second]) = [0] ∧
    viewed (runPair 4107 [first,second]) = [0] ∧
    viewed (runPair 2052 [first]) = [] ∧
    viewed (CodeC10InputChecks.sample [] 2053 [first,reset,second]) = [0] := by
  decide +kernel

theorem erased :
    (erase (runPair 4107 [first,reset,second])).raw = pair ∧
    (erase (runPair 4106 [first,reset,second])).raw = [encode ⟨.integer,1,0⟩,[]] ∧
    (erase (runPair 2052 [first])).raw = [[],[]] ∧
    (erase (CodeC10InputChecks.sample [List.replicate 513 1] 2053 [first])).raw =
      List.replicate 65 [] := by
  decide +kernel

theorem oneRead :
    let a := runPair 2053 [first]
    CodeC10InputStages.execute a = CodeC10InputStages.execute (erase a) ∧
    (CodeC10InputStages.execute a).isSome ∧
    ¬CodeC10InputTransport.Alike a.raw (erase a).raw := by
  intro a
  refine ⟨(CodeC10InputErase.identical a).2.symm,?_,?_⟩
  · unfold a
    decide +kernel
  · intro same
    have h := same 1 0
    revert h
    unfold a
    decide +kernel

end SoraSwap.NumericStageExamples
