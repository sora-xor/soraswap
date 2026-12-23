/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionBuffer
import SoraSwap.EmissionInput

/-! Writer instructions before byte budgeting. The reference uses Nat.
Native scalar widths and unsupported alternatives must be checked before
a program can yield an output. -/
namespace SoraSwap.EmissionOps
open StateRoot (Bytes)
open StatementMessage (uleb)
open EmissionBuffer (Program)
open ExportCodec (Codec)
open ExportList (many encode)

inductive Op where
  | raw (block : Bytes)
  | byte (tag : UInt8)
  | number (bits n : Nat)
  | reject

abbrev Code := List Op

def Op.ok : Op → Bool
  | .raw _ | .byte _ => true
  | .number width n => decide (n < 2^width)
  | .reject => false

def Op.blocks : Op → Program
  | .raw block => EmissionBuffer.raw block
  | .byte tag => EmissionBuffer.byte tag
  | .number _ n => EmissionBuffer.nat n
  | .reject => []

def valid (c : Code) := c.all Op.ok

def blocks (c : Code) := c.flatMap Op.blocks

def render (c : Code) := (blocks c).flatten

def raw (b : Bytes) : Code := [.raw b]
def byte (t : UInt8) : Code := [.byte t]
def size (n : Nat) : Code := [.number 64 n]
def index (n : Nat) : Code := [.number 32 n]
def reject : Code := [.reject]

def field (b : Bytes) := size b.length ++ raw b

variable {α β : Type}

def series (xs : List α) (emit : α → Code) : Code :=
  size xs.length ++ xs.flatMap emit

theorem valid_append (a b : Code) :
    valid (a ++ b) = true ↔ valid a = true ∧ valid b = true := by
  simp [valid]

theorem valid_size (n : Nat) : valid (size n) = true ↔ n < 2^64 := by
  simp [valid,size,Op.ok]

theorem valid_index (n : Nat) : valid (index n) = true ↔ n < 2^32 := by
  simp [valid,index,Op.ok]

theorem valid_field (b : Bytes) : valid (field b) = true ↔ b.length < 2^64 := by
  simp [field,valid,raw,Op.ok,size]

theorem valid_loop (xs : List α) (emit : α → Code) :
    valid (xs.flatMap emit) = true ↔ ∀ x ∈ xs, valid (emit x) = true := by
  induction xs with
  | nil => simp [valid]
  | cons x xs ih => simp [valid_append,ih]

theorem valid_series (xs : List α) (emit : α → Code) :
    valid (series xs emit) = true ↔ xs.length < 2^64 ∧ ∀ x ∈ xs, valid (emit x) = true := by
  rw [series,valid_append,valid_size,valid_loop]

theorem impossible : valid reject = false := by rfl

theorem append (a b : Code) : render (a ++ b) = render a ++ render b := by
  simp [render,blocks]

theorem literal (b : Bytes) : render (raw b) = b := by
  simp [render,blocks,raw,Op.blocks,EmissionBuffer.raw_flat]

theorem tag (t : UInt8) : render (byte t) = [t] := by
  simp [render,blocks,byte,Op.blocks,EmissionBuffer.byte_flat]

theorem number (n : Nat) : render (size n) = uleb n := by
  simp [render,blocks,size,Op.blocks,EmissionBuffer.nat_flat]

theorem small (n : Nat) : render (index n) = uleb n := by
  simp [render,blocks,index,Op.blocks,EmissionBuffer.nat_flat]

theorem bytes (b : Bytes) : render (field b) = uleb b.length ++ b := by
  rw [field,append,number,literal]

theorem loop (c : Codec β) (emit : α → Code) (f : α → β)
    (xs : List α) (ok : ∀ x ∈ xs, render (emit x) = c.put (f x)) :
    render (xs.flatMap emit) = encode c (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,append,ok x List.mem_cons_self,List.map_cons,encode,
      ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]

theorem series_map (c : Codec β) (emit : α → Code) (f : α → β)
    (xs : List α) (ok : ∀ x ∈ xs, render (emit x) = c.put (f x)) :
    render (series xs emit) = (many c).put (xs.map f) := by
  rw [series,append,number,loop c emit f xs ok]
  simp [many]

theorem series_self (c : Codec α) (emit : α → Code)
    (xs : List α) (ok : ∀ x, render (emit x) = c.put x) :
    render (series xs emit) = (many c).put xs := by
  simpa using series_map c emit id xs (fun x _ => ok x)

theorem reject_at {p q : Code} : valid (p ++ reject ++ q) = false := by
  simp [valid,reject,Op.ok]

end SoraSwap.EmissionOps
