/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentTrace
import SoraSwap.CodeIntentGuards
import SoraSwap.CodeIntentDecode

/-! Execute the loaded image on the frame host, then decode proposals.
A transfer expression gets its value from the same pre-call row as its tests. -/
namespace SoraSwap.CodeIntentExecution
open CodeIntentMachine (invoke)
open CodeIntentGuards (account asset quantity reply answers)
open CodeIntentSpec (spec)
open CodeIntentSelect (Frame select cost)
open CodeIntentDecode (Raw Transfer parse decoded expected)
open CodePolicy (Loaded)
open Escrow (Row Outcome)
open Ledger (Op)

variable {n : Nat}

theorem actual {x : Loaded} (ok : CodeIntentImage.Checked x) (f : Frame n) :
    invoke (CodeIntentBlocks.load x.file) f.method (reply f) = some (spec (select f)) := by
  have result := CodeIntentTrace.image ok (select f)
  unfold CodeIntentMachine.interpret CodeIntentMachine.execute at result
  rw [CodeIntentSelect.entry] at result
  exact (CodeIntentReplay.replay result).2 (answers f)

def packet (f : Frame n) : Transfer → Option (Op n)
  | (a,b,c,q) => do
    return ⟨← asset f c,.transfer (← account f a) (← account f b) (← quantity f q)⟩

structure Proposal (n : Nat) where
  ops : List (Op n)
  row : Row n

def opening (f : Frame n) (ops : List (Op n)) : Proposal n :=
  ⟨ops,⟨⟨f.caller,f.asset,f.qty,f.deadline.toNat,
    .intent f.output f.minimum f.bps.toNat f.nonce.toNat⟩,f.slot,none⟩⟩

def closing (f : Frame n) (r : Row n) (m : Outcome) (ops : List (Op n)) : Proposal n :=
  ⟨ops,{r with result := some ⟨f.caller,f.slot,m⟩}⟩

def resolve (f : Frame n) (raw : Raw) : Option (Proposal n) := do
  let ops ← raw.transfers.mapM (packet f)
  match raw.change with
  | .opened => return opening f ops
  | .cancelled => return closing f (← f.row) .cancelled ops
  | .filled _ =>
    let r ← f.row
    return closing f r (.filled f.amountOut (cost f.market r)) ops

def inspect (file : CodeImage.File) (f : Frame n) :=
  invoke (CodeIntentBlocks.load file) f.method (reply f)

def preview (file : CodeImage.File) (f : Frame n) :=
  ((inspect file f).bind parse).bind (resolve f)

theorem previewed {x : Loaded} (ok : CodeIntentImage.Checked x) (f : Frame n) :
    preview x.file f = (expected (select f)).bind (resolve f) := by
  rw [preview,inspect,actual ok,Option.bind_some,decoded]

end SoraSwap.CodeIntentExecution
