/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentHash
import SoraSwap.I105Radix

/-! Asset definition addresses on the public argument path. The version octet forces exactly 28 Base58 digits, including when the UUID starts with zero. -/
namespace SoraSwap.AssetAddress

open I105Radix (value number digits)
open SigningFiles (Bytes)

def alphabet := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".toList

def symbol (i : Nat) := if h : i < alphabet.length then alphabet[i] else '?'

def read : List Char → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let i := alphabet.idxOf c
    if i < alphabet.length then (read cs).map (i :: ·) else none

def uuid (id : Bytes) :=
  id.length = 16 ∧ ((id[6]?.getD 0).toNat / 16 = 4) ∧ ((id[8]?.getD 0).toNat / 64 = 2)

instance (id : Bytes) : Decidable (uuid id) := by unfold uuid; infer_instance

def checksum (id : Bytes) := (ArgumentHash.digest (1 :: id)).take 4

def payload (id : Bytes) : Bytes := 1 :: (id ++ checksum id)

def code (id : Bytes) := digits 58 28 (number (payload id))

def render (id : Bytes) := String.ofList ((code id).map symbol)

def raw (ds : List Nat) := (digits 256 21 (value 58 ds)).map Nat.toUInt8

def choose (s : String) (id : Bytes) :=
  if uuid id ∧ render id = s then some id else none

def select (s : String) (ds : List Nat) := choose s (((raw ds).drop 1).take 16)

def parse (s : String) : Option Bytes :=
  if s.toList.length ≠ 28 then none else (read s.toList).bind (select s)

variable {id other : Bytes} {s : String}

theorem alphabet_size : alphabet.length = 58 ∧ alphabet.Nodup := by decide +kernel

theorem read_back (ds : List Nat) (ok : ∀ i ∈ ds, i < 58) :
    read (ds.map symbol) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have bound : d < alphabet.length := by rw [alphabet_size.1]; exact ok d (.head _)
    have position : alphabet.idxOf (symbol d) = d := by
      rw [symbol,dite_eq_left bound,alphabet_size.2.idxOf_getElem d bound]
    simp only [List.map_cons,read,position,ite_eq_left bound,ih (fun i h => ok i (.tail d h))]
    rfl

theorem sizes (ok : uuid id) : (checksum id).length = 4 ∧ (payload id).length = 21 := by
  have len : (checksum id).length = 4 := by
    rw [checksum,List.length_take,ArgumentHash.length]; rfl
  exact ⟨len,by rw [payload,List.length_cons,List.length_append,ok.1,len]⟩

theorem hash (ok : uuid id) : ∃ digest, ArgumentHash.Conforms (1::id) digest ∧
    checksum id = digest.take 4 :=
  ⟨_,ArgumentHash.exact.mpr ⟨by rw [List.length_cons,ok.1]; decide,rfl⟩,rfl⟩

theorem range (ok : uuid id) :
    58^27 ≤ number (payload id) ∧ number (payload id) < 58^28 := by
  have len : (id ++ checksum id).length = 20 := by rw [List.length_append,ok.1,(sizes ok).1]
  have small := I105Radix.number_lt (id ++ checksum id)
  rw [len] at small
  rw [payload,I105Radix.number_cons,len]
  simp only [UInt8.toNat_ofNat]
  omega

theorem width (id : Bytes) : (render id).toList.length = 28 := by
  simp [render,code,I105Radix.length_digits]

theorem recover (ok : uuid id) : raw (code id) = payload id := by
  have good : ∀ b ∈ (payload id).map UInt8.toNat, b < 256 := by
    intro b h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact c.toNat_lt
  have inv := I105Radix.digits_value (by decide) good
  rw [List.length_map,(sizes ok).2] at inv
  rw [raw,code,I105Radix.value_digits (by decide) (range ok).2,number,inv]
  simp [List.map_map,Function.comp_def]

theorem reconstruct (ok : uuid id) :
    read (render id).toList = some (code id) ∧ raw (code id) = 1 :: (id ++ checksum id) := by
  refine ⟨?_,recover ok⟩
  rw [render,String.toList_ofList]
  exact read_back _ (I105Radix.digits_lt (b := 58) (by decide) 28 _)

theorem selected {x : Bytes} :
    choose s x = some id ↔ uuid id ∧ render id = s ∧ x = id := by
  unfold choose
  split
  · rename_i h; exact ⟨fun eq => by cases eq; exact ⟨h.1,h.2,rfl⟩,
      fun h => congrArg some h.2.2⟩
  · rename_i no
    exact ⟨by simp,fun ⟨a,b,c⟩ => (no ⟨c.symm ▸ a,c.symm ▸ b⟩).elim⟩

theorem cut (ok : uuid id) : ((raw (code id)).drop 1).take 16 = id := by
  have aux (x : Bytes) (len : x.length = 16) (rest : Bytes) :
      ((1 :: (x ++ rest)).drop 1).take 16 = x := List.take_left' len
  rw [recover ok]
  exact aux id ok.1 (checksum id)

theorem exact : parse s = some id ↔ uuid id ∧ render id = s := by
  rw [parse]
  split
  · rename_i bad
    exact ⟨by simp,fun h => (bad (h.2 ▸ width id)).elim⟩
  · rw [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨ds,_,h⟩
      obtain ⟨a,b,_⟩ := selected.mp h
      exact ⟨a,b⟩
    · rintro ⟨ok,rfl⟩
      exact ⟨code id,(reconstruct ok).1,selected.mpr ⟨ok,rfl,cut ok⟩⟩

theorem roundtrip (ok : uuid id) : parse (render id) = some id :=
  exact.mpr ⟨ok,rfl⟩

theorem unique (a : uuid id) (b : uuid other) :
    render id = render other ↔ id = other := by
  constructor
  · intro same
    exact Option.some.inj ((roundtrip a).symm.trans ((congrArg parse same).trans (roundtrip b)))
  · rintro rfl; rfl

end SoraSwap.AssetAddress
