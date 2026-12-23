/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedQuantity
import SoraSwap.StatementMessage
import SoraSwap.Ledger

/-! Project the identifier, mintability, scope policy and total quantity
from the compact canonical AssetDefinition. The remaining fields are
opaque and must be byte-identical on an existing definition. -/
namespace SoraSwap.KeyedDefinition
open StateRoot (Bytes)
open StatementMessage (uleb)
open Ledger (Policy)

def pack (xs : List Bytes) := xs.foldr (fun field tail => uleb field.length ++ (field ++ tail)) []

def count : Nat → Bytes → Option (Nat × Bytes)
  | 0,_ | _,[] => none
  | n+1,b::bs => if b < 128 then some (b.toNat,bs) else do
      let (v,tail) ← count n bs
      return (b.toNat-128+128*v,tail)

def fields : Nat → Bytes → Option (List Bytes)
  | 0,_ => some []
  | n+1,raw => do
    let (size,rest) ← count 10 raw
    guard (size ≤ rest.length)
    let tail ← fields n (rest.drop size)
    return rest.take size :: tail

def mintable : Bytes → Option Policy
  | [0,0,0,0] => some .unlimited
  | [1,0,0,0] => some .once
  | [2,0,0,0] => some .closed
  | _ => none

structure View where
  stable : List Bytes
  policy : Policy
  quantity : Nat
  deriving DecidableEq

def read (id raw : Bytes) : Option View := do
  let xs ← fields 13 raw
  guard (pack xs = raw)
  let [key,name,description,alias,spec,policy,logo,metadata,scope,domain,owner,total,privacy] := xs
    | none
  guard (key = id ∧ (scope = [0,0,0,0] ∨ scope = [1,0,0,0]))
  let m ← mintable policy
  let qty ← KeyedQuantity.quantity total
  return ⟨[key,name,description,alias,spec,logo,metadata,scope,domain,owner,privacy],m,qty⟩

def current (id : Bytes) : Option Bytes → Option View
  | none => some ⟨[],.absent,0⟩
  | some raw => read id raw

def unchanged (id : Bytes) (old new : Option Bytes) :=
  old.isNone || decide ((current id old).map View.stable = (current id new).map View.stable)

variable {id raw : Bytes} {v : View}

/-- Equality of packed bytes uniquely determines the fields, including
the length and position of the mintability and supply fields. -/
theorem unique {xs ys : List Bytes} (eq : pack xs = pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change [] = uleb y.length ++ (y ++ pack ys) at eq
      rw [uleb.eq_def] at eq
      split at eq <;> contradiction
  | cons x xs ih =>
    cases ys with
    | nil =>
      change uleb x.length ++ (x ++ pack xs) = [] at eq
      rw [uleb.eq_def] at eq
      split at eq <;> contradiction
    | cons y ys =>
      change uleb x.length ++ (x ++ pack xs) = uleb y.length ++ (y ++ pack ys) at eq
      obtain ⟨size,rest⟩ := StatementMessage.uleb_inj eq
      obtain ⟨rfl,tail⟩ := List.append_inj rest size
      rw [ih tail]

theorem checked (ok : read id raw = some v) :
    ∃ name description alias spec policy logo metadata scope domain owner total privacy,
      raw = pack [id,name,description,alias,spec,policy,logo,metadata,scope,domain,owner,total,privacy] ∧
      v.stable = [id,name,description,alias,spec,logo,metadata,scope,domain,owner,privacy] ∧
      (scope = [0,0,0,0] ∨ scope = [1,0,0,0]) ∧ mintable policy = some v.policy ∧
      KeyedQuantity.quantity total = some v.quantity := by
  simp only [read,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨xs,_,_,framed,other⟩ := ok
  simp [guard] at framed
  split at other
  · simp only [Option.bind_eq_some_iff,Option.some.injEq] at other
    obtain ⟨_,key,policy,valid,q,qty,rfl⟩ := other
    simp [guard] at key
    rw [key.1] at framed ⊢
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,framed.symm,rfl,by have h := key.2; grind,valid,qty⟩
  · contradiction

end SoraSwap.KeyedDefinition
