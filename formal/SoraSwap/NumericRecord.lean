/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericFrame

/-! V1 numeric atoms in schema order. Identifier positions remain typed literals pending their own native codecs. -/
namespace SoraSwap.NumericRecord

open NumericScalar (Scalar Kind Valid value)
open NumericFrame (envelope frame)
open AssetValues (Value Values decode schema)
open AssetABI (Param)
open AssetPayload (Fields)
open NoritoChecksum (Bytes)

def numeric : AssetABI.Kind → Option Kind
  | .integer => some .integer
  | .decimal => some .decimal
  | .quantity => some .quantity
  | _ => none

inductive Atom where
  | pointer (raw : Bytes)
  | literal (v : Value)
  | missing
  deriving DecidableEq, Repr

def atom (v : Value) : Atom :=
  match numeric v.kind with
  | none => .literal v
  | some k => match NumericScalar.recover k v.text with
    | none => .missing
    | some x => .pointer (envelope x)

def read : Atom → Option Value
  | .pointer raw => (NumericFrame.parse raw).map value
  | .literal v => if numeric v.kind = none then some v else none
  | .missing => none

def atoms (vs : Values) := vs.map fun pair => atom pair.2

def restore : List Param → List Atom → Option Values
  | [], [] => some []
  | p::ps, a::rest => do
    let v ← read a
    if v.kind ≠ p.kind then none else
      return (p.key,v) :: (← restore ps rest)
  | _, _ => none

variable {vs ws : Values} {params : List Param} {args fields : Fields} {v : Value}
  {k : Kind} {x : Scalar} {i : Nat} {key : String}

theorem type_iff : numeric v.kind = some k ↔ v.kind = k.abi := by
  cases v <;> cases k <;> simp [numeric,Value.kind,Kind.abi]

structure Packet (vs : Values) (i : Nat) (v : Value) (k : Kind) (x : Scalar) : Prop where
  valid : Valid x
  typed : x.kind = k
  decoded : value x = v
  stored : (atoms vs)[i]? = some (.pointer (envelope x))
  checked : NumericFrame.parse (envelope x) = some x
  size : (envelope x).length ≤ 148

theorem assigned (ok : AssetValues.parse v.text v.kind = some v) (num : numeric v.kind = some k) :
    ∃ x, Valid x ∧ x.kind = k ∧ value x = v ∧ atom v = .pointer (envelope x) := by
  have parsed := ok
  rw [type_iff.mp num] at parsed
  obtain ⟨x,h,kind,eq,r⟩ := NumericScalar.forward parsed
  exact ⟨_,h,kind,eq,by simp only [atom,num,r]⟩

theorem restored (ok : AssetValues.parse v.text v.kind = some v) : read (atom v) = some v := by
  cases h : numeric v.kind with
  | none => simp [atom,h,read]
  | some k =>
    obtain ⟨x,valid,_,eq,stored⟩ := assigned ok h
    rw [stored,read,NumericFrame.exact.mpr ⟨valid,rfl⟩,Option.map_some,eq]

theorem recover (ok : decode args params = some vs) : restore params (atoms vs) = some vs := by
  induction params generalizing vs with
  | nil => cases ok; rfl
  | cons p ps ih =>
    obtain ⟨s,_,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨v,h,more⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨tail,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨kind,text⟩ := AssetValues.canonical h
    have r := restored (v := v) (by rw [kind,text]; exact h)
    change restore _ (atom v :: atoms tail) = _
    simp only [restore,r,Option.bind_eq_bind,Option.bind_some,kind,ne_eq,not_true_eq_false,
      ↓reduceIte,ih rest,pure]

theorem packet (ok : decode args params = some vs) (atIndex : vs[i]? = some (key,v))
    (num : numeric v.kind = some k) : ∃ x, Packet vs i v k x := by
  have mem := List.mem_of_getElem? atIndex
  have valid := ((AssetValues.decoded ok).2 _ mem).2
  obtain ⟨x,h,kind,eq,stored⟩ := assigned valid num
  refine ⟨x,h,kind,eq,?_,NumericFrame.exact.mpr ⟨h,rfl⟩,(NumericFrame.bounds h).2.2.1⟩
  simp only [atoms,List.getElem?_map,atIndex,Option.map_some,stored]

theorem Packet.unique {y : Scalar} (a : Packet vs i v k x) (b : Packet vs i v k y) :
    x = y :=
  NumericScalar.unique a.valid b.valid (a.decoded.trans b.decoded.symm)

structure Checked (params : List Param) (vs : Values) : Prop where
  ordered : schema vs = params
  size : (atoms vs).length = params.length
  roundtrip : restore params (atoms vs) = some vs
  numericAt : ∀ (i : Nat) key v, vs[i]? = some (key,v) → ∀ k, numeric v.kind = some k →
    ∃ x, Packet vs i v k x
  allRead : ∀ (i : Nat) key v, vs[i]? = some (key,v) →
    (atoms vs)[i]?.bind read = some v

theorem checked (ok : decode args params = some vs) : Checked params vs := by
  have decoded := AssetValues.decoded ok
  refine ⟨decoded.1,?_,recover ok,fun _ _ _ h _ num => packet ok h num,?_⟩
  · rw [← decoded.1]; simp [schema,atoms]
  · intro i key v h
    have valid := ((AssetValues.decoded ok).2 _ (List.mem_of_getElem? h)).2
    rw [atoms,List.getElem?_map,h,Option.map_some,Option.bind_some]
    exact restored valid

theorem injective (a : Checked params vs) (b : Checked params ws) :
    atoms vs = atoms ws ↔ vs = ws := by
  constructor
  · intro eq
    have r := a.roundtrip
    rw [eq,b.roundtrip] at r
    exact (Option.some.inj r).symm
  · rintro rfl; rfl

end SoraSwap.NumericRecord
