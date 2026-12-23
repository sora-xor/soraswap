/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuotedSize
import SoraSwap.I105Radix
import SoraSwap.I105Symbols

/-! Canonical V1 contract spelling. The decoded payload contains a
version, an eight-byte dataspace and a twenty-byte digest prefix. The
canonical check recomputes Bech32m and all three zero padding bits. -/
namespace SoraSwap.ContractLiteral

open NoritoChecksum (Bytes)
open I105Radix (value digits number)
open ClientEcho (utf8)
open I105Symbols.Projection (input)

def alphabet := "qpzry9x8gf2tvdw0s3jn54khce6mua7l".toList

def symbol (i : Nat) := if h : i < alphabet.length then alphabet[i] else '?'

def read : List Char → Option (List Nat)
  | [] => some []
  | c :: cs =>
    let i := alphabet.idxOf c
    if i < alphabet.length then (read cs).map (i :: ·) else none

def checksum (ds : List Nat) :=
  let hrp := "irohac".toList.map Char.toNat
  let expanded := hrp.map (· >>> 5) ++ [0] ++ hrp.map (· &&& 0x1f)
  let residue := (expanded ++ ds ++ List.replicate 6 0).foldl input 1 ^^^ 0x2bc830a3
  (List.range 6).map fun i => (residue >>> (5 * (5-i))) &&& 31

def V1 (bs : Bytes) := bs.length = 29 ∧ bs.head? = some 1

instance (bs : Bytes) : Decidable (V1 bs) := by unfold V1; infer_instance

def code (bs : Bytes) := digits 32 47 (number bs * 8)

def render (bs : Bytes) :=
  String.ofList ("irohac1".toList ++ ((code bs ++ checksum (code bs)).map symbol))

def raw (ds : List Nat) := (digits 256 29 (value 32 ds / 8)).map Nat.toUInt8

def choose (s : String) (bs : Bytes) :=
  if V1 bs ∧ render bs = s then some bs else none

def parse (s : String) : Option Bytes :=
  if s.toList.length ≠ 60 then none else
    (read ((s.toList.drop 7).take 47)).bind fun ds => choose s (raw ds)

/-- Structural conditions alone suffice for the byte length. A native reader
may discard leftover bits or accept either checksum variant. -/
def Shape (s : String) :=
  ∃ ds check : List Nat, ds.length * 5 / 8 = 29 ∧ check.length = 6 ∧
    (∀ i ∈ ds ++ check, i < 32) ∧
    s = String.ofList ("irohac1".toList ++ (ds ++ check).map symbol)

variable {bs other : Bytes} {s : String}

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

theorem width (ds : List Nat) (ok : ∀ i ∈ ds, i < 32) :
    QuotedSize.width (ds.map symbol) = ds.length := by
  have alphabetAscii : ∀ i : Fin 32, (symbol i.val).utf8Size = 1 := by decide +kernel
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,QuotedSize.cons,alphabetAscii ⟨d,ok d (.head _)⟩,
      ih (fun i h => ok i (.tail d h)),List.length_cons,Nat.add_comm]

theorem length (shape : Shape s) : (utf8 s).length = 60 := by
  obtain ⟨ds,cs,n,m,small,rfl⟩ := shape
  have groups : ds.length = 47 := by omega
  change QuotedSize.width _ = _
  rw [QuotedSize.append,width _ small,List.length_append,groups,m]
  rfl

theorem shape (xs : Bytes) : Shape (render xs) := by
  refine ⟨code xs,checksum (code xs),by rw [code,I105Radix.length_digits],
    by simp [checksum],?_,rfl⟩
  intro d h
  rcases List.mem_append.mp h with mem | mem
  · exact I105Radix.digits_lt (by decide : 0 < 32) _ _ _ mem
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.lt_succ_of_le Nat.and_le_right

theorem recover (ok : V1 bs) : raw (code bs) = bs := by
  have small := I105Radix.number_lt bs
  rw [ok.1] at small
  have room : number bs * 8 < 32^47 := by omega
  have good : ∀ b ∈ bs.map UInt8.toNat, b < 256 := by
    intro b h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact c.toNat_lt
  have inv := I105Radix.digits_value (by decide) good
  rw [List.length_map,ok.1] at inv
  rw [raw,code,I105Radix.value_digits (by decide) room,Nat.mul_div_cancel _ (by decide),number,inv]
  simp [List.map_map,Function.comp_def]

theorem roundtrip (ok : V1 bs) : parse (render bs) = some bs := by
  have go (ds : List Nat) (n : ds.length = 47) (lt : ∀ i ∈ ds, i < 32) :
      let t := String.ofList ("irohac1".toList ++ (ds ++ checksum ds).map symbol)
      t.toList.length = 60 ∧ read ((t.toList.drop 7).take 47) = some ds := by
    dsimp only
    rw [String.toList_ofList,List.length_append,List.length_map,List.length_append,n,
      show (checksum ds).length = 6 by simp [checksum],
      List.drop_left' (show "irohac1".toList.length = 7 from rfl),
      List.map_append,List.take_left' (by rw [List.length_map,n])]
    exact ⟨rfl,read_back ds lt⟩
  have cut : (render bs).toList.length = 60 ∧
      read (((render bs).toList.drop 7).take 47) = some (code bs) :=
    go _ (I105Radix.length_digits ..) (I105Radix.digits_lt (by decide) _ _)
  rw [parse,ite_eq_right (fun no => no cut.1),cut.2,Option.bind_some,recover ok,choose,
    ite_eq_left ⟨ok,rfl⟩]

theorem selected {x : Bytes} : choose s x = some bs ↔ V1 bs ∧ render bs = s ∧ x = bs := by
  unfold choose
  split
  · rename_i yes
    exact ⟨fun eq => by cases eq; exact ⟨yes.1,yes.2,rfl⟩,fun h => congrArg some h.2.2⟩
  · rename_i no
    exact ⟨by simp,fun ⟨a,b,c⟩ => (no ⟨c.symm ▸ a,c.symm ▸ b⟩).elim⟩

theorem exact : parse s = some bs ↔ V1 bs ∧ render bs = s := by
  constructor
  · rw [parse]
    split
    · simp
    intro hit
    obtain ⟨_,_,result⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨a,b,_⟩ := selected.mp result
    exact ⟨a,b⟩
  · rintro ⟨ok,rfl⟩
    exact roundtrip ok

theorem unique (a : V1 bs) (b : V1 other) : render bs = render other ↔ bs = other := by
  constructor
  · intro same
    exact Option.some.inj ((roundtrip a).symm.trans ((congrArg parse same).trans (roundtrip b)))
  · rintro rfl; rfl

end SoraSwap.ContractLiteral
