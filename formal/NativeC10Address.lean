/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOwnerRules
import SoraSwap.AssetAddress

/-!
Canonical C10 address, dataspace and non-signing contract subject.
The address verifier intentionally accepts only the Bech32m spelling
emitted by ContractAddress::derive. No digest injectivity assumption.
-/
namespace SoraSwap.NativeC10Address
open SigningFiles (Bytes)
open I105Radix (digits number value)
open NativeOwnerRules (Encoding owner)
open AccountHeader (blake personal)

def be (width x : Nat) : Bytes := (digits 256 width x).map Nat.toUInt8

theorem width (n x : Nat) : (be n x).length = n := by
  simp [be,I105Radix.length_digits]

theorem roundNumber {n x : Nat} (fit : x < 256 ^ n) : number (be n x) = x := by
  rw [be,number,List.map_map]
  have back : (digits 256 n x).map (UInt8.toNat ∘ Nat.toUInt8) = digits 256 n x := by
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro d mem
    have lt := I105Radix.digits_lt (b := 256) (by decide) n x d mem
    simp [Nat.mod_eq_of_lt lt]
  rw [back,I105Radix.value_digits (by decide) fit]

def alphabet := "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList
def symbol (i : Nat) := if h : i < alphabet.length then alphabet[i] else '?'
def read : List Char → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let i := alphabet.idxOf c
    if i < alphabet.length then (read cs).map (i :: ·) else none

theorem alphabet_size : alphabet.length = 32 ∧ alphabet.Nodup := by decide +kernel

theorem read_back (ds : List Nat) (ok : ∀ i ∈ ds, i < 32) :
    read (ds.map symbol) = some ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have bound : d < alphabet.length := by rw [alphabet_size.1]; exact ok d (.head _)
    have position : alphabet.idxOf (symbol d) = d := by
      rw [symbol,dite_eq_left bound,alphabet_size.2.idxOf_getElem d bound]
    simp only [List.map_cons,read,position,ite_eq_left bound,ih (fun i h => ok i (.tail d h))]
    rfl

def polymod (a b : Nat) :=
  let top := a >>> 25
  let start := ((a &&& 0x1ffffff) <<< 5) ^^^ b
  let generators := [0x3b6a57b2,0x26508e6d,0x1ea119fa,0x3d4233dd,0x2a1462b3]
  generators.zipIdx.foldl (fun acc p => if top.testBit p.2 then acc ^^^ p.1 else acc) start

def checksum (data : List Nat) :=
  let hrp := "irohac".toList.map Char.toNat
  let parts := hrp.map (· / 32) ++ [0] ++ hrp.map (· % 32)
  let rem := (parts ++ data ++ List.replicate 6 0).foldl polymod 1
  digits 32 6 (rem ^^^ 0x2bc830a3)

def data (bs : Bytes) := digits 32 47 (number bs * 8)
def render (bs : Bytes) : String :=
  String.ofList ("irohac1".toList ++ (data bs).map symbol ++ (checksum (data bs)).map symbol)

def raw (ds : List Nat) := be 29 (value 32 ds / 8)

def choose (s : String) (bs : Bytes) : Option Bytes :=
  if bs.head? = some 1 ∧ render bs = s then some bs else none

def parse (s : String) : Option Bytes :=
  if s.toList.length ≠ 60 then none else
    (read ((s.toList.drop 7).take 47)).bind fun ds => choose s (raw ds)

theorem literalWidth (bs : Bytes) : (render bs).toList.length = 60 := by
  simp only [render,String.toList_ofList,List.length_append,List.length_map,checksum,data,
    I105Radix.length_digits]
  rfl

theorem recover (bs : Bytes) (size : bs.length = 29) : raw (data bs) = bs := by
  have small := I105Radix.number_lt bs
  rw [size] at small
  have fit : number bs * 8 < 32 ^ 47 := by omega
  have good : ∀ b ∈ bs.map UInt8.toNat, b < 256 := by
    intro b mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    exact c.toNat_lt
  have back := I105Radix.digits_value (by decide) good
  rw [List.length_map,size] at back
  rw [raw,data,I105Radix.value_digits (by decide) fit,Nat.mul_div_cancel _ (by decide),be,number,back]
  simp [List.map_map,Function.comp_def]

theorem strip (bs : Bytes) :
    ((render bs).toList.drop 7).take 47 = (data bs).map symbol := by
  rw [render,String.toList_ofList,List.append_assoc,List.drop_left' (by decide)]
  exact List.take_left' (by simp [data,I105Radix.length_digits])

theorem accept {s : String} {bs : Bytes} {ds : List Nat} (width : s.toList.length = 60)
    (readOk : read ((s.toList.drop 7).take 47) = some ds) (id : raw ds = bs)
    (version : bs.head? = some 1) (name : render bs = s) : parse s = some bs := by
  rw [parse,ite_eq_right (fun bad => bad width),readOk,Option.bind_some,id,choose,ite_eq_left ⟨version,name⟩]

theorem roundtrip {bs : Bytes} (size : bs.length = 29) (version : bs.head? = some 1) :
    parse (render bs) = some bs := by
  apply accept (literalWidth bs) _ (recover bs size) version rfl
  rw [strip]
  exact read_back (data bs) (I105Radix.digits_lt (b := 32) (by decide) 47 _)

theorem exact {bs : Bytes} {s : String} :
    parse s = some bs ↔ bs.length = 29 ∧ bs.head? = some 1 ∧ render bs = s := by
  constructor
  · intro h
    unfold parse at h
    split at h
    · cases h
    obtain ⟨ds,_,hit⟩ := Option.bind_eq_some_iff.mp h
    unfold choose at hit
    split at hit
    · rename_i accepted
      cases Option.some.inj hit
      exact ⟨width _ _,accepted⟩
    · cases hit
  · rintro ⟨size,version,rfl⟩
    exact roundtrip size version

structure Deployment where
  network : Bytes
  deployer : Bytes
  space : UInt64
  nonce : UInt64

def preimage (d : Deployment) : Bytes :=
  "iroha:contract-address:v1".toUTF8.data.toList ++ d.network ++ be 8 d.space.toNat ++
    be 8 d.nonce.toNat ++ be 4 d.deployer.length ++ d.deployer

def payload (d : Deployment) : Bytes :=
  1 :: (be 8 d.space.toNat ++ (ArgumentHash.digest (preimage d)).take 20)

def derive (d : Deployment) := render (payload d)

def dataspace (s : String) :=
  (parse s).map fun bs => number ((bs.drop 1).take 8)

theorem spaceOf {s : String} (i : UInt64) (tail : Bytes)
    (read : parse s = some (1 :: (be 8 i.toNat ++ tail))) :
    dataspace s = some i.toNat := by
  rw [dataspace,read,Option.map_some]
  change some (number ((be 8 i.toNat ++ tail).take 8)) = some i.toNat
  rw [List.take_left' (width 8 i.toNat),roundNumber]
  exact i.toNat_lt

theorem address (d : Deployment) :
    parse (derive d) = some (payload d) ∧ dataspace (derive d) = some d.space.toNat := by
  have size : (payload d).length = 29 := by
    rw [payload,List.length_cons,List.length_append,width,List.length_take,ArgumentHash.length]
    rfl
  have eq := roundtrip size (by rfl)
  exact ⟨eq,spaceOf d.space ((ArgumentHash.digest (preimage d)).take 20) eq⟩

theorem frame (d : Deployment) (network : d.network.length = 32)
    (id : I105.Projection.valid d.deployer = true) :
    (preimage d).length = 127 ∧
    ArgumentHash.Conforms (preimage d) (ArgumentHash.digest (preimage d)) := by
  have len : (preimage d).length = 127 := by
    simp only [preimage,List.length_append,width,network,(I105.bounds id).1]
    rfl
  exact ⟨len,ArgumentHash.exact.mpr ⟨by rw [len]; decide,rfl⟩⟩

def domain := "iroha:contract-subject:v1".toUTF8.data.toList

def subjectFrame (s : String) : Bytes :=
  [20] ++ be 8 domain.length ++ domain ++ be 8 1 ++ be 8 s.toUTF8.size ++ s.toUTF8.data.toList

def identifier (s : String) : Bytes := [20,0] ++ blake personal (subjectFrame s)
def subject (enc : Encoding) (s : String) := enc.name (identifier s)

theorem protocol (s : String) : I105.Projection.valid (identifier s) = true := by
  simp [identifier,I105.Projection.valid,AccountHeader.digest_size]

theorem separate (enc : Encoding) (s : String) (pk : SigningBoundary.Seed) :
    subject enc s ≠ owner enc pk := by
  intro eq
  have bytes := enc.injective (protocol s) (I105.ed_valid pk.val) eq
  have impossible := congrArg List.head? bytes
  change some (20 : UInt8) = some 4 at impossible
  contradiction

end SoraSwap.NativeC10Address
