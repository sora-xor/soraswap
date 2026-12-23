/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StatementMessage

/-! Unambiguous private reader fields. The continuation after a decoded
value is preserved exactly. Only complete canonical documents reach the
checked reader. -/
namespace SoraSwap.ExportCodec
open StateRoot (Bytes Word)
open StatementMessage (uleb)

structure Codec (α : Type) where
  put : α → Bytes
  get : Bytes → Option (α × Bytes)
  inverse : ∀ a tail, get (put a ++ tail) = some (a,tail)

variable {α β : Type}

def parse (c : Codec α) (wire : Bytes) : Option α := do
  let (x,rest) ← c.get wire
  if rest = [] ∧ c.put x = wire then some x else none

theorem exact (c : Codec α) (x : α) (wire : Bytes) :
    parse c wire = some x ↔ c.put x = wire := by
  constructor
  · unfold parse
    cases h : c.get wire with
    | none => simp
    | some item =>
      obtain ⟨a,rest⟩ := item
      simp only [bind,Option.bind]
      split
      · intro eq; cases eq; exact (by assumption : rest = [] ∧ c.put x = wire).2
      · intro eq; contradiction
  · rintro rfl
    have yes : c.get (c.put x) = some (x,[]) := by simpa using c.inverse x []
    simp [parse,yes]

theorem injective (c : Codec α) {x y : α} {s t : Bytes}
    (eq : c.put x ++ s = c.put y ++ t) : x = y ∧ s = t := by
  have h := c.inverse x s
  rw [eq,c.inverse] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem unique (c : Codec α) {x y : α} : c.put x = c.put y ↔ x = y :=
  ⟨fun h => (injective c (congrArg (· ++ []) h)).1,congrArg c.put⟩

def adapt (c : Codec α) (out : β → α) (into : α → β) (ok : ∀ x, into (out x) = x) :
    Codec β where
  put x := c.put (out x)
  get bs := (c.get bs).map fun p => (into p.1,p.2)
  inverse x bs := by simp [c.inverse,ok]

def pair (c : Codec α) (d : Codec β) : Codec (α × β) where
  put p := c.put p.1 ++ d.put p.2
  get bs := do
    let (x,tail) ← c.get bs
    let (y,rest) ← d.get tail
    return ((x,y),rest)
  inverse p bs := by simp [List.append_assoc,c.inverse,d.inverse]

def readNat : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: xs =>
    if x.toNat < 128 then some (x.toNat,xs)
    else (readNat xs).map fun p => (x.toNat-128 + 128*p.1,p.2)

theorem decodeNat (n : Nat) (tail : Bytes) :
    readNat (uleb n ++ tail) = some (n,tail) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [uleb.eq_def]
    split
    · rename_i h
      have small : n.toUInt8.toNat = n := by
        change n % 256 = n
        omega
      simp [readNat,small,h]
    · rename_i h
      have v : (128 + n % 128).toUInt8.toNat = 128 + n % 128 := by
        change (128 + n % 128) % 256 = _
        omega
      rw [List.cons_append,readNat,v,ite_eq_right (by omega),ih (n / 128) (by omega)]
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
      exact ⟨by omega,trivial⟩

def nat : Codec Nat := ⟨uleb,readNat,decodeNat⟩

def bytes : Codec Bytes where
  put bs := uleb bs.length ++ bs
  get input := do
    let (n,tail) ← readNat input
    if n ≤ tail.length then some (tail.take n,tail.drop n) else none
  inverse a bs := by simp [List.append_assoc,decodeNat]

def word : Codec Word where
  put w := bytes.put w.val
  get input := do
    let (v,tail) ← bytes.get input
    if h : v.length = 32 then some (⟨v,h⟩,tail) else none
  inverse w bs := by simp [bytes.inverse,w.property]

def bool : Codec Bool where
  put b := if b then [1] else [0]
  get
    | 0 :: xs => some (false,xs)
    | 1 :: xs => some (true,xs)
    | _ => none
  inverse b bs := by cases b <;> rfl

end SoraSwap.ExportCodec
