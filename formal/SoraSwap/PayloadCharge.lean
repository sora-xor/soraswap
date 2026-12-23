/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PayloadFields
import SoraSwap.CallBudget
import SoraSwap.IdentifierBody
import SoraSwap.Mantissa

/-! One authority fee limit. The transaction carries the component, UUID and bare Quantity. The UI digit count is a validation input. -/
namespace SoraSwap.PayloadCharge

open NoritoChecksum (Bytes little read)
open CallBudget (Charge order)
open PayloadFields (encode readField Small)

set_option exponentiation.threshold 512

structure Terms where
  component : Nat
  asset : String
  mantissa : Nat
  scale : Nat
  deriving DecidableEq, Repr

def terms (c : Charge) : Terms := ⟨order c.kind,c.asset,c.mantissa,c.scale⟩

def number (m : Nat) : Bytes :=
  let bs := Mantissa.encode (m : Int)
  little 4 bs.length ++ bs

def quantity (m scale : Nat) := encode [number m,little 4 scale]

def fields (c : Terms) (uuid : Bytes) :=
  [little 4 c.component,IdentifierBody.octets uuid,quantity c.mantissa c.scale]

def build (c : Terms) : Option Bytes :=
  if c.scale = 0 ∨ c.mantissa % 10 ≠ 0 then
    (AssetAddress.parse c.asset).map fun uuid => encode (fields c uuid)
  else none

def restore (bs : Bytes) : Terms :=
  let q := readField bs 2
  ⟨read (readField bs 0),AssetAddress.render (IdentifierBody.strip (readField bs 1)),
   (Mantissa.decode ((readField q 0).drop 4)).toNat,read (readField q 1)⟩

def Good (t : Terms) :=
  t.component ≤ 1 ∧ t.scale ≤ 28 ∧ 0 < t.mantissa ∧ t.mantissa < 2^511

variable {t : Terms} {uuid raw : Bytes} {m scale : Nat}

theorem good {f : CallBudget.Fee} {limit : Nat} (safe : CallBudget.SafeQuote limit f)
    (c : Charge) (mem : c ∈ f.charges) : Good (terms c) := by
  obtain ⟨_,s,_,pos,small⟩ := safe.2.2.2.2.2 c mem
  refine ⟨?_,s,pos,small⟩
  change order c.kind ≤ 1
  cases c.kind <;> decide

theorem number_size (ok : m < 2^511) : (number m).length ≤ 68 := by
  have pos : AssetNumber.Fits (m : Int) := by unfold AssetNumber.Fits; omega
  have h := Mantissa.length pos
  simp only [number,List.length_append,NoritoChecksum.length]
  omega

theorem quantity_size (ok : m < 2^511) (scale : Nat) : (quantity m scale).length ≤ 76 := by
  have h := PayloadFields.limit [number m,little 4 scale]
  simp only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    NoritoChecksum.length] at h
  have b := number_size ok
  unfold quantity
  omega

theorem quantity_back (ok : m < 2^511) (sc : scale ≤ 28) :
    (Mantissa.decode ((readField (quantity m scale) 0).drop 4)).toNat = m ∧
    read (readField (quantity m scale) 1) = scale := by
  have small : Small [number m,little 4 scale] := by
    have h := number_size ok
    simp [Small,NoritoChecksum.length]; omega
  have cut : (number m).drop 4 = Mantissa.encode (m : Int) :=
    List.drop_left' (NoritoChecksum.length ..)
  rw [quantity,PayloadFields.field small (n := 0) (bs := number m) rfl,
    PayloadFields.field small (n := 1) (bs := little 4 scale) rfl,
    cut,Mantissa.inverse,NoritoChecksum.roundtrip (by omega : scale < 256^4)]
  exact ⟨rfl,rfl⟩

theorem canonical (yes : build t = some raw) :
    (t.scale = 0 ∨ t.mantissa % 10 ≠ 0) ∧
    ∃ id, AssetAddress.parse t.asset = some id ∧ encode (fields t id) = raw := by
  rw [build] at yes
  split at yes
  · exact ⟨by assumption,Option.map_eq_some_iff.mp yes⟩
  · contradiction

theorem recovered (ok : Good t) (yes : build t = some raw) :
    restore raw = t ∧ raw.length ≤ 118 ∧
    ∃ id, AssetAddress.uuid id ∧ AssetAddress.render id = t.asset ∧
      raw = encode (fields t id) := by
  obtain ⟨id,got,rfl⟩ := (canonical yes).2
  obtain ⟨valid,txt⟩ := AssetAddress.exact.mp got
  have size := (IdentifierBody.uuid id).2.trans (congrArg (2 * ·) valid.1)
  have len := quantity_size ok.2.2.2 t.scale
  have small : Small (fields t id) := by
    simp [Small,fields,NoritoChecksum.length,size]; omega
  have back := quantity_back ok.2.2.2 ok.2.1
  have kind : t.component < 256^4 := by have h := ok.1; omega
  refine ⟨?_,?_,id,valid,txt,rfl⟩
  · simp only [restore,PayloadFields.field small (n := 0) (bs := little 4 t.component) rfl,
      PayloadFields.field small (n := 1) (bs := IdentifierBody.octets id) rfl,
      PayloadFields.field small (n := 2) (bs := quantity t.mantissa t.scale) rfl,
      NoritoChecksum.roundtrip kind,(IdentifierBody.uuid _).1,txt,back.1,back.2]
  · have h := PayloadFields.limit (fields t id)
    simp only [fields,List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,NoritoChecksum.length,size] at h
    unfold fields
    omega

end SoraSwap.PayloadCharge
