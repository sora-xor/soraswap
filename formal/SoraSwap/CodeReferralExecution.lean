/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralDecode

/-! Resolve the decoded key, amount and source/destination expressions.
A binding without a parent writes no parent key. The previous value is
preserved until we use the empty-row invariant. -/
namespace SoraSwap.CodeReferralExecution
open CodeReferralSelect (Frame select)
open CodeReferralDecode (Edit Packet Raw parse decoded expected inspect)
open CodeReferralGuards (quantity account)
open ReferralExecution (Book put)
open CodePolicy (Loaded)
open Ledger (Op)

variable {n m : Nat}

structure Proposal (n m : Nat) where
  op : Option (Op n)
  book : Book n m

def transfer (f : Frame n m) : Option Packet → Option (Option (Op n))
  | none => some none
  | some (a,b,.field (.lit 3),q) => do
    return some ⟨f.config.asset,.transfer (← account f a) (← account f b) (← quantity f q)⟩
  | _ => none

def increment (b : Book n m) (i : Fin m) (q : Nat) : Book n m :=
  let before := b i
  put b i {before with pending := before.pending + q, earned := before.earned + q}

def add (f : Frame n m) (b : Book n m) (i : Option (Fin m)) :
    Option CodeReferralMachine.Cell → Option (Book n m)
  | none => some b
  | some amount => do return increment b (← i) (← quantity f amount)

def write (f : Frame n m) : Edit → Option (Book n m)
  | .bind linked =>
    some (put f.book f.member ⟨some f.actor,if linked then some f.parent else f.row.parent,0,0,0,0⟩)
  | .credit x y => do
    let first ← add f f.book (some f.member) x
    add f first f.row.parent y
  | .claim =>
    some (put f.book f.member {f.row with
      pending := 0
      paid := f.row.paid + f.row.pending
      count := f.row.count + 1})

def resolve (f : Frame n m) (raw : Raw) : Option (Proposal n m) := do
  return ⟨← transfer f raw.transfer,← write f raw.edit⟩

def preview (file : CodeImage.File) (f : Frame n m) :=
  ((inspect file f).bind parse).bind (resolve f)

theorem actual {x : Loaded} (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    preview x.file f = (expected (select f)).bind (resolve f) := by
  rw [preview,CodeReferralDecode.actual ok,Option.bind_some,decoded]

end SoraSwap.CodeReferralExecution
