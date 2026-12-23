/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventProjection
import SoraSwap.KeyedDefinition

/-! Bare Norito EventBox. Check each compact field boundary by repacking
all fields, including both shared data wrappers. Only the interiors of
unrelated event families are opaque. -/
namespace SoraSwap.EventWire
open StateRoot (Bytes)
open EventProjection (Effect Item Family)
open KeyedDefinition (pack fields)

def tag (n : UInt8) (body : Bytes) : Bytes := [n,0,0,0] ++ pack [body]
def box (data : Bytes) := tag 2 (pack [pack [data]])

def frame (count : Nat) (raw : Bytes) : Option (List Bytes) := do
  let xs ← fields count raw
  guard (pack xs = raw)
  return xs

def single (raw : Bytes) : Option Bytes := do
  let [x] ← frame 1 raw | none
  return x

def split : Bytes → Option (UInt8 × Bytes)
  | n::0::0::0::bs => (single bs).map (fun x => (n,x))
  | _ => none

def payload : Effect Bytes → Bool × Bytes
  | .created k q => (false,tag 0 (pack [k,q]))
  | .added k q => (false,tag 2 (pack [k,q]))
  | .removed k q => (false,tag 3 (pack [k,q]))
  | .transferred k l q => (false,tag 4 (pack [k,l,q]))
  | .registered _ x => (true,tag 0 x)
  | .closed k q a => (true,tag 5 (pack [k,q,a]))
  | .total k q => (true,tag 6 (pack [k,q]))

def wrap (d : Option Bytes) (definition : Bool) (inner : Bytes) :=
  match d with
  | none => box (tag (if definition then 4 else 3) inner)
  | some id => box (tag 1 (tag (if definition then 2 else 3) (pack [id,inner])))

def encode (x : Item Bytes) :=
  let (kind,inner) := payload x.effect
  wrap x.domain kind inner

def asset (raw : Bytes) : Option (Effect Bytes) := do
  let (n,body) ← split raw
  if n = 4 then
    let [k,l,q] ← frame 3 body | none
    return .transferred k l q
  let [k,q] ← frame 2 body | none
  match n with
  | 0 => return .created k q
  | 2 => return .added k q
  | 3 => return .removed k q
  | _ => none

def definition (raw : Bytes) : Option (Effect Bytes) := do
  let (n,body) ← split raw
  match n with
  | 0 =>
    let k::_ ← frame 13 body | none
    let _ ← KeyedDefinition.read k body
    return .registered k body
  | 5 =>
    let [k,q,a] ← frame 3 body | none
    return .closed k q a
  | 6 =>
    let [k,q] ← frame 2 body | none
    return .total k q
  | _ => none

inductive Route where
  | other
  | selected (domain : Option Bytes) (definition : Bool) (inner : Bytes)

def route (raw : Bytes) : Option Route := do
  let (n,shared) ← split raw
  guard (n < 6)
  if n ≠ 2 then return .other
  let outer ← single shared
  let data ← single outer
  let (t,body) ← split data
  guard (t < 26)
  if t = 3 ∨ t = 4 then return .selected none (t == 4) body
  if t ≠ 1 then return .other
  let (u,nested) ← split body
  guard (u < 21)
  if u ≠ 2 ∧ u ≠ 3 then return .other
  let [d,e] ← frame 2 nested | none
  return .selected (some d) (u == 2) e

def decode (raw : Bytes) : Family :=
  match route raw with
  | none => .unsupported
  | some .other => .unrelated
  | some (.selected domain isDef inner) =>
    match (if isDef then definition inner else asset inner) with
    | none => .unsupported
    | some e =>
      let x : Item Bytes := ⟨domain,e⟩
      if encode x = raw then .asset x else .unsupported

variable {raw : Bytes} {x : Item Bytes} {n : Nat} {xs : List Bytes}

theorem framed (ok : frame n raw = some xs) : pack xs = raw := by
  simp only [frame,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,_,_,accepted,rfl⟩ := ok
  simpa [guard] using accepted

theorem one (k : Bytes) (ok : single raw = some k) : raw = pack [k] := by
  simp only [single,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨ys,seen,rest⟩ := ok
  split at rest <;> simp_all [← framed seen]

theorem tagged {i : UInt8} {x : Bytes} (ok : split raw = some (i,x)) :
    raw = tag i x := by
  unfold split at ok
  split at ok
  · obtain ⟨body,seen,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact congrArg ([i,0,0,0] ++ ·) (one _ seen)
  · contradiction

theorem selected (ok : decode raw = .asset x) :
    raw = encode x ∧ ∃ isDef inner, route raw = some (.selected x.domain isDef inner) ∧
      (if isDef then definition inner else asset inner) = some x.effect := by
  unfold decode at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> try contradiction
  cases ok
  exact ⟨by symm; assumption,_,_,by assumption,by assumption⟩

theorem unrelated (ok : decode raw = .unrelated) : route raw = some .other := by
  unfold decode at ok
  split at ok <;> try contradiction
  · assumption
  split at ok <;> try contradiction
  dsimp only at ok
  split at ok <;> contradiction

end SoraSwap.EventWire
