/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateLayout

/-! Physical path reconstruction and projection. Only a declared field
    is eligible for an absent-key default. -/
namespace SoraSwap.StateCell
open StateRoot (Bytes utf8)
open StateRecord (Shape)
open StateLayout (Field)
open AssetValues (Value)
open AssetABI (Kind)
open CanonicalRequest (hex)

structure Codec where
  profile : IdSyntax.Profile
  network : UInt16

structure Slot where
  field : Field
  index : Nat
  suffix : String
  kind : Kind
  deriving DecidableEq

def Slot.name (s : Slot) :=
  if s.suffix = "" then s.field.name else s.field.name ++ "." ++ s.suffix

def slots (owner : String) :=
  (StateLayout.fields owner).flatMap fun f =>
    f.shape.fields.zipIdx.map fun (item,i) => Slot.mk f i item.1 item.2

def select (owner name : String) (key : Option Value) :=
  (slots owner).find? fun s => decide (s.name = name ∧ s.field.key = key.map Value.kind)

def base (address field : String) :=
  utf8 "sc/" ++ hex (StateRoot.hash (utf8 address)).val ++ [47] ++ utf8 field

def keyRecord (c : Codec) (k : Value) : Option Bytes := do
  let x ← MixedAtom.encode c.profile c.network (NumericRecord.atom k)
  if StateRecord.atom c.profile c.network k.kind x = some k then
    return StateRecord.pack (Shape.scalar k.kind).digest [x]
  else none

def path (c : Codec) (address field : String) : Option Value → Option Bytes
  | none => some (base address field)
  | some k => (keyRecord c k).map fun raw => base address field ++ [47] ++ hex raw

/-- Interpret every pointer using its own declared kind. The KRV1 parser
    checks exact arity before the two lists are paired. -/
def atoms (c : Codec) (shape : Shape) (xs : List Bytes) :=
  shape.fields.zipWith (fun f x => StateRecord.atom c.profile c.network f.2 x) xs

/-- IVM's STATE_MAX_VALUE_BYTES applies to the whole stored payload.
    A successful projection requires a well-typed record in every field. -/
def project (c : Codec) (s : Slot) (raw : Bytes) : Option Value :=
  if raw.length ≤ 512 * 1024 then do
    let xs ← StateRecord.parse s.field.shape raw
    let vs := atoms c s.field.shape xs
    if s.field.shape.fields[s.index]? = some (s.suffix,s.kind) ∧ vs.all Option.isSome = true
      then vs[s.index]?.join else none
  else none

def decode (c : Codec) (s : Slot) : Option Bytes → Option (Option Value)
  | none => some none
  | some raw => (project c s raw).map some

variable {c : Codec} {owner name address field : String} {k v : Value}
    {raw : Bytes} {s : Slot} {key : Option Value} {payload : Option Bytes}

theorem declared (ok : select owner name key = some s) :
    s.field ∈ StateLayout.fields owner ∧ s.name = name ∧ s.field.key = key.map Value.kind ∧
      s.field.shape.fields[s.index]? = some (s.suffix,s.kind) := by
  have yes := List.find?_some ok
  obtain ⟨label,kind⟩ := of_decide_eq_true yes
  obtain ⟨f,member,hit⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some ok)
  obtain ⟨⟨⟨suffix,k⟩,i⟩,entry,rfl⟩ := List.mem_map.mp hit
  exact ⟨member,label,kind,List.mem_zipIdx_iff_getElem?.mp entry⟩

theorem keyed (ok : keyRecord c k = some raw) :
    ∃ x, MixedAtom.Verified c.profile c.network k x ∧
      raw = StateRecord.pack (Shape.scalar k.kind).digest [x] ∧
      StateRecord.atom c.profile c.network k.kind x = some k := by
  simp only [keyRecord,bind,pure,Option.bind_eq_some_iff] at ok
  obtain ⟨x,_,eq⟩ := ok
  split at eq
  · rename_i h
    cases eq
    exact ⟨x,(StateRecord.typed h).2,rfl,h⟩
  · contradiction

theorem unique_key {j : Value} (kind : k.kind = j.kind)
    (one : keyRecord c k = some raw) (two : keyRecord c j = some raw) : k = j := by
  obtain ⟨x,h,rfl,left⟩ := keyed one
  obtain ⟨y,g,eq,right⟩ := keyed two
  have recover (a : Bytes) (small : a.length ≤ 336) :
      StateRecord.extract 1 (StateRecord.stream [a]) = [a] :=
    StateRecord.extracted [a] (by simp; omega)
  have same := congrArg (fun bs => StateRecord.extract 1 (bs.drop 86)) eq
  simp only [StateRecord.payload,recover x h.bound,recover y g.bound,List.cons.injEq] at same
  rw [kind,same.1,right] at left
  exact (Option.some.inj left).symm

theorem unique_path {j : Value} (kind : k.kind = j.kind)
    (one : path c address field (some k) = some raw)
    (two : path c address field (some j) = some raw) : k = j := by
  obtain ⟨x,left,rfl⟩ := Option.map_eq_some_iff.mp one
  obtain ⟨y,right,eq⟩ := Option.map_eq_some_iff.mp two
  have same := CanonicalRequest.hex_inj (List.append_cancel_left eq)
  exact unique_key kind left (same ▸ right)

theorem missing : decode c s payload = some none ↔ payload = none := by
  cases payload <;> simp [decode]

/-- Every declared atom has a verified value at the same index in the
    same bounded record. The selected index yields the requested value. -/
theorem projected_all (ok : decode c s payload = some (some v)) :
    ∃ xs, payload = some (StateRecord.pack s.field.shape.digest xs) ∧
      (StateRecord.pack s.field.shape.digest xs).length ≤ 512 * 1024 ∧
      xs.length = s.field.shape.fields.length ∧
      s.field.shape.fields[s.index]? = some (s.suffix,s.kind) ∧
      ∀ i label kind, s.field.shape.fields[i]? = some (label,kind) →
        ∃ x u, xs[i]? = some x ∧ StateRecord.atom c.profile c.network kind x = some u ∧
          u.kind = kind ∧ MixedAtom.Verified c.profile c.network u x ∧
          (i = s.index → u = v) := by
  cases payload with
  | none => simp [decode] at ok
  | some data =>
    obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    unfold project at hit
    split at hit
    · rename_i small
      obtain ⟨xs,parsed,found⟩ := Option.bind_eq_some_iff.mp hit
      dsimp only at found
      split at found
      · rename_i ready
        obtain ⟨_,same,len⟩ := StateRecord.exact parsed
        refine ⟨xs,congrArg some same.symm,by rwa [same],len,ready.1,?_⟩
        intro i label kind fieldAt
        have lt : i < xs.length := by
          rw [len]
          exact (List.getElem?_eq_some_iff.mp fieldAt).choose
        have entry : (atoms c s.field.shape xs)[i]? =
            some (StateRecord.atom c.profile c.network kind xs[i]) := by
          rw [atoms,List.getElem?_zipWith,fieldAt,List.getElem?_eq_getElem lt]
        have valid := List.all_eq_true.mp ready.2 _ (List.mem_iff_getElem?.mpr ⟨i,entry⟩)
        obtain ⟨u,typed⟩ := Option.isSome_iff_exists.mp valid
        obtain ⟨actual,verified⟩ := StateRecord.typed typed
        refine ⟨xs[i],u,List.getElem?_eq_getElem lt,typed,actual,verified,?_⟩
        intro chosen
        rw [← chosen,entry,typed] at found
        exact Option.some.inj found
      · contradiction
    · contradiction

theorem projected (ok : decode c s payload = some (some v)) :
    ∃ xs x, payload = some (StateRecord.pack s.field.shape.digest xs) ∧
      xs.length = s.field.shape.fields.length ∧ xs[s.index]? = some x ∧ v.kind = s.kind ∧
      MixedAtom.Verified c.profile c.network v x := by
  obtain ⟨xs,eq,_,len,slot,all⟩ := projected_all ok
  obtain ⟨x,u,idx,_,kind,verified,chosen⟩ := all _ _ _ slot
  rw [← chosen rfl]
  exact ⟨xs,x,eq,len,idx,kind,verified⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem pot_projection :
    let c : Codec := ⟨⟨fun _ => false,fun _ => false⟩,369⟩
    let s : Slot := ⟨⟨"BinFeePotBase",some .integer,.pot⟩,0,"0",.quantity⟩
    let qty := NumericFrame.envelope ⟨.quantity,17,0⟩
    let raw := fun y => StateRecord.pack Shape.pot.digest [qty,y]
    decode c s (some (raw (NumericFrame.envelope ⟨.decimal,2,0⟩))) =
        some (some (.quantity (17 * 10^28))) ∧
      (StateRecord.parse .pot (raw [])).isSome = true ∧
      decode c s (some (raw [])) = none ∧
      decode c s (some (raw qty)) = none := by
  decide +kernel

end SoraSwap.StateCell
