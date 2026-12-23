/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Pointers
import SoraSwap.CodeC10GuestCatalog

/-! Every fetched C10 literal load in the checked bundle evaluates to the
declared scalar or the address of an intact pointer frame in the image.
The address is relative to the end of the 48-byte fixed header. -/
namespace SoraSwap.CodeC10LiteralLoads
open CodeImage (File)
open CodeC10Policy (Loaded)
open CodeC10GuestCatalog (Catalog executable)
open CodeC10ControlStep (Bank fetchAt read)
open CodeC10BytePC (Word)
open CodeC10GuestISA (Reply lower eval update set)
open CodeC10Literals (Within start finish payload scalar kind)
open CodeC10Pointers (Table Pointer slice)
open NoritoChecksum (little)
open CodeC10Header (part)
open PayloadHash (signing)

def Tables (xs : List Loaded) := ∀ x ∈ xs, Table x.file

structure Constant (f : File) (d op i : Nat) (v : Word) : Prop where
  instruction : lower f (.literal op d i) = some (.constant d v)
  effect : ∀ b ld host,
    (lower f (.literal op d i)).bind (eval b ld host) = some (set d v)
  registers : ∀ b j, read (update b (set d v)) j =
    if j = 0 then 0 else if j = d then v else read b j
  memory : (set d v).stores = []

structure Address (f : File) (d i : Nat) (v : Word) : Prop where
  constant : Constant f d 0x34 i v
  location : v.toNat + 48 = start f i
  row : Within f i
  pointer : Pointer f i
  frame : ((little f.size f.raw).drop (v.toNat + 48)).take (finish f i - start f i) =
    slice f (start f i) 7 ++ payload f i ++ signing (payload f i)

structure Value (f : File) (d i : Nat) (v : Word) : Prop where
  constant : Constant f d 0x35 i v
  row : Within f i
  descriptor : kind f i = 1
  width : finish f i = start f i + 8
  number : v.toNat = part f.raw (start f i) 8
  frame : ((little f.size f.raw).drop (start f i)).take 8 = little 8 v.toNat

structure Verified (xs : List Loaded) : Prop where
  tables : Tables xs
  pointers : ∀ x ∈ xs, ∀ pc d i, fetchAt x.file pc = some (.literal 0x34 d i) →
    ∃ v, Address x.file d i v
  integers : ∀ x ∈ xs, ∀ pc d i, fetchAt x.file pc = some (.literal 0x35 d i) →
    ∃ v, Value x.file d i v

variable {f : File} {d op i : Nat} {v : Word} {x : Loaded} {xs : List Loaded}

theorem constant (inst : lower f (.literal op d i) = some (.constant d v)) :
    Constant f d op i v := by
  exact ⟨inst,fun b ld host => by rw [inst]; rfl,fun b j => CodeC10GuestISA.overwrite b d j v,rfl⟩

theorem empty : Tables [] := by
  intro x h
  contradiction

theorem cons (ok : CodeC10Pointers.check x.file = true) (rest : Tables xs) :
    Tables (x::xs) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl|hit
  · exact CodeC10Pointers.verified y.proof.valid ok
  · exact rest _ hit

theorem address (table : Table f) {a : CodeC10GuestISA.Action}
    (inst : lower f (.literal 0x34 d i) = some a) : ∃ v, Address f d i v := by
  obtain ⟨row,k,lo,rfl⟩ := CodeC10GuestISA.pointer inst
  have p := table.pointerAt row.2.1 k
  have limit := table.limit
  have location : (BitVec.ofNat 64 (start f i - 48)).toNat + 48 = start f i := by
    have inside := row
    unfold Within at inside
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨_,constant inst,location,row,p,by rw [location]; exact table.frame row.2.1 p⟩

theorem value {a : CodeC10GuestISA.Action} (inst : lower f (.literal 0x35 d i) = some a) :
    ∃ v, Value f d i v := by
  obtain ⟨n,ok,rfl⟩ := CodeC10GuestISA.integer inst
  unfold scalar at ok
  split at ok <;> try contradiction
  rename_i checked
  obtain ⟨inside,tag,width⟩ := checked
  cases ok
  have num : (BitVec.ofNat 64 (part f.raw (start f i) 8)).toNat = part f.raw (start f i) 8 := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  refine ⟨_,constant inst,inside,tag,width,num,?_⟩
  unfold Within at inside
  rw [CodeC10Pointers.fileSlice (by omega),CodeC10Pointers.bytes,num]

theorem verified (catalog : Catalog xs) (tables : Tables xs) : Verified xs := by
  refine ⟨tables,?_,?_⟩
  · intro y hit pc dst index decoded
    obtain ⟨_,complete⟩ := catalog y hit
    obtain ⟨_,inst⟩ := executable (x := y) complete decoded
    exact address (tables y hit) inst
  · intro y hit pc dst index decoded
    obtain ⟨_,complete⟩ := catalog y hit
    obtain ⟨_,inst⟩ := executable (x := y) complete decoded
    exact value inst

end SoraSwap.CodeC10LiteralLoads
