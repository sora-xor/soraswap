/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportCodec

/-! List counts include empty collections. Options have a tag separate
from any following byte count. No element decoder receives a default
value on missing input. -/
namespace SoraSwap.ExportList
open ExportCodec (Codec decodeNat readNat)
open StateRoot (Bytes)
open StatementMessage (uleb)

variable {α : Type}

def encode (c : Codec α) : List α → Bytes
  | [] => []
  | x :: xs => c.put x ++ encode c xs

def collect (c : Codec α) : Nat → Bytes → Option (List α × Bytes)
  | 0,bs => some ([],bs)
  | n+1,bs => do
    let (x,rest) ← c.get bs
    let (xs,tail) ← collect c n rest
    return (x::xs,tail)

theorem inverse (c : Codec α) (xs : List α) (tail : Bytes) :
    collect c xs.length (encode c xs ++ tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [collect,encode,List.append_assoc,c.inverse,ih]

def many (c : Codec α) : Codec (List α) where
  put xs := uleb xs.length ++ encode c xs
  get bs := do
    let (n,tail) ← readNat bs
    collect c n tail
  inverse xs bs := by simp [List.append_assoc,decodeNat,inverse]

def optional (c : Codec α) : Codec (Option α) where
  put
    | none => [0]
    | some x => 1 :: c.put x
  get
    | 0 :: tail => some (none,tail)
    | 1 :: tail => (c.get tail).map fun p => (some p.1,p.2)
    | _ => none
  inverse x bs := by
    cases x with
    | none => rfl
    | some a => simp [c.inverse]

def domain (tag : Bytes) (c : Codec α) : Codec α where
  put x := tag ++ c.put x
  get bs := if bs.take tag.length = tag then c.get (bs.drop tag.length) else none
  inverse x bs := by simp [List.append_assoc,c.inverse]

theorem suffix (c : Codec α) (x : α) {tail : Bytes} (nonempty : tail ≠ []) :
    ExportCodec.parse c (c.put x ++ tail) = none := by
  simp [ExportCodec.parse,c.inverse,nonempty]

end SoraSwap.ExportList
