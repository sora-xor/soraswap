/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeImage
import SoraSwap.NoritoChecksum
import SoraSwap.PayloadHash

/-!
Read the immutable pointer and integer literals used for nested calls.
The receiver address still comes from live storage. A binding identifies
an artifact by its marked hash and a zero-based CNTR entry ordinal.
-/
namespace SoraSwap.CodeBinding

open CodeImage (File layout)
open CodeHeader (part alpha chars)
open NoritoChecksum (crc little read)

structure Binding where
  hash : Nat
  index : Nat
  deriving DecidableEq

/-- Absolute positions in the complete image, in bytes. Descriptor offsets
    are relative to the literal section. The high byte carries the kind. -/
def base (f : File) := 57 + part f.raw 53 4
def count (f : File) := part f.raw (base f + 4) 4
def first (f : File) := base f + 16 + 8 * count f
def stop (f : File) := first f + part f.raw (base f + 12) 4
def descriptor (f : File) (i : Nat) := base f + 16 + 8 * i
def kind (f : File) (i : Nat) := part f.raw (descriptor f i + 7) 1
def start (f : File) (i : Nat) := base f + part f.raw (descriptor f i) 7
def finish (f : File) (i : Nat) :=
  if i + 1 = count f then stop f else start f (i + 1)

def Within (f : File) (i : Nat) :=
  layout f = true ∧ i < count f ∧ first f ≤ start f i ∧ start f i < finish f i ∧
    finish f i ≤ stop f ∧ stop f ≤ f.offset ∧ f.offset ≤ f.size

instance (f : File) (i : Nat) : Decidable (Within f i) := by unfold Within; infer_instance

def scalar (f : File) (index : Nat) : Option Nat :=
  if Within f index ∧ kind f index = 1 ∧ finish f index = start f index + 8 then
    some (part f.raw (start f index) 8)
  else none

/-- A pointer consists of a seven-byte TLV header, framed Norito value
    and a 32-byte marked digest. The Norito frame has a 40-byte header. -/
def size (f : File) (i : Nat) := finish f i - (start f i + 39)
def data (f : File) (i : Nat) := start f i + 7
def body (f : File) (i : Nat) := data f i + 40

def fieldBytes (f : File) (pos len : Nat) := little len (part f.raw pos len)

def payload (f : File) (i : Nat) := fieldBytes f (data f i) (size f i)
def contents (f : File) (i : Nat) := fieldBytes f (body f i) (size f i - 40)

/-- For the selected pointer literals the payload fits in one BLAKE2b
    block. The big-endian TLV length then occupies just its last byte.
    The binding, path and blob schema have distinct Norito schema IDs. -/
def Frame (f : File) (i schema flags : Nat) :=
  Within f i ∧ kind f i = 0 ∧ 40 ≤ size f i ∧ size f i ≤ 128 ∧
    part f.raw (start f i) 6 = 0x010900 ∧ part f.raw (start f i + 6) 1 = size f i ∧
    part f.raw (data f i) 23 = schema ∧
    part f.raw (data f i + 23) 8 = size f i - 40 ∧ part f.raw (data f i + 39) 1 = flags ∧
    part f.raw (data f i + 31) 8 = (crc (contents f i)).toNat ∧
    part f.raw (data f i + size f i) 32 = read (PayloadHash.signing (payload f i))

instance (f : File) (i s b : Nat) : Decidable (Frame f i s b) := by unfold Frame; infer_instance

def bindingTag := 0x00bf992ded351c0074484d40188817b7fa00003054524e
def pathTag := 0x009d89efce00816da41f0c49c4ef036efe00003054524e
def schemaTag := 0x00138316645e51b5babbb4f338dfd353fc00003054524e

/-- ContractCallBindingV1 uses canonical compact field widths 32 and 4.
    The last digest byte has the Iroha low-bit marker. -/
def Canonical (f : File) (i : Nat) :=
  Frame f i bindingTag 2 ∧ size f i = 78 ∧
  part f.raw (body f i) 1 = 32 ∧ part f.raw (body f i + 32) 1 % 2 = 1 ∧
  part f.raw (body f i + 33) 1 = 4

instance (f : File) (i : Nat) : Decidable (Canonical f i) := by unfold Canonical; infer_instance

def decode (f : File) (index : Nat) : Option Binding :=
  if Canonical f index then
    some ⟨part f.raw (body f index + 1) 32, part f.raw (body f index + 34) 4⟩
  else none

def keySize (f : File) (i : Nat) := part f.raw (body f i) 1
def keyWord (f : File) (i : Nat) := part f.raw (body f i + 1) (keySize f i)

/-- A direct receiver storage key is a single compact ASCII identifier. -/
def stateKey (f : File) (index : Nat) : Option String :=
  if Frame f index pathTag 2 ∧ 0 < keySize f index ∧ keySize f index + 41 = size f index ∧
      alpha (keyWord f index % 256) = true then
    (chars (keySize f index) (keyWord f index)).map String.ofList
  else none

/-- Fixed KSV1 schema for a single Blob leaf. -/
def addressSchema (f : File) (index : Nat) : Bool :=
  decide (Frame f index schemaTag 0 ∧ size f index = 56 ∧
    part f.raw (body f index) 16 = 0x060500013156534b0000000000000008)

variable {f : File} {i s b n : Nat} {x y : Binding} {key : String}

theorem Within.bounds (inside : Within f i) :
    descriptor f i + 8 ≤ first f ∧ first f ≤ start f i ∧ start f i < finish f i ∧
    finish f i ≤ f.offset ∧ f.offset ≤ f.size := by
  obtain ⟨_,idx,lo,lt,hi,off,file⟩ := inside
  exact ⟨by unfold descriptor first; omega,lo,lt,Nat.le_trans hi off,file⟩

theorem Within.adjacent (inside : Within f (i+1)) :
    finish f i = start f (i+1) := by
  simp [finish,Nat.ne_of_lt inside.2.1]

theorem Frame.extent (valid : Frame f i s b) :
    finish f i = data f i + size f i + 32 ∧
    body f i + (size f i - 40) = data f i + size f i := by
  have low := valid.2.2.1
  unfold body data size at *
  omega

/-- A successful pointer check supplies a CRC register trace over the
    Norito body and a BLAKE2b trace over the entire Norito frame. -/
theorem Frame.integrity (valid : Frame f i s b) :
    (∃ z, NoritoChecksum.Run NoritoChecksum.mask (contents f i) z ∧
      part f.raw (data f i + 31) 8 = (z ^^^ NoritoChecksum.mask).toNat) ∧
    (∃ out, PayloadHash.Conforms (payload f i) out ∧
      part f.raw (data f i + size f i) 32 = read (DetachedSigning.Projection.mark out)) := by
  obtain ⟨_,_,_,hi,_,_,_,_,_,checksum,digest⟩ := valid
  refine ⟨⟨_,NoritoChecksum.run.mpr rfl,checksum⟩,⟨_,(PayloadHash.exact ..).mpr ⟨?_,rfl⟩,digest⟩⟩
  rw [payload,fieldBytes,NoritoChecksum.length]
  exact Nat.lt_of_le_of_lt hi (by decide +kernel)

theorem scalar_iff : scalar f i = some n ↔
    Within f i ∧ kind f i = 1 ∧ finish f i = start f i + 8 ∧
    part f.raw (start f i) 8 = n := by
  simp [scalar,and_assoc]

theorem decode_iff : decode f i = some x ↔
    Canonical f i ∧ part f.raw (body f i + 1) 32 = x.hash ∧
      part f.raw (body f i + 34) 4 = x.index := by
  cases x
  simp [decode]

theorem unique (left : decode f i = some x) (right : decode f i = some y) : x = y :=
  Option.some.inj (left.symm.trans right)

theorem binding (ok : decode f i = some x) :
    Frame f i bindingTag 2 ∧
    descriptor f i + 8 ≤ first f ∧ first f ≤ start f i ∧
    finish f i = start f i + 117 ∧ finish f i ≤ f.offset ∧ f.offset ≤ f.size ∧
    x.hash = part f.raw (start f i + 48) 32 ∧ x.hash < 2^256 ∧
    x.index = part f.raw (start f i + 81) 4 ∧ x.index < 2^32 ∧ scalar f i = none := by
  obtain ⟨⟨fr,len,_⟩,hash,idx⟩ := decode_iff.mp ok
  obtain ⟨desc,lo,_,hi,limit⟩ := fr.1.bounds
  refine ⟨fr,desc,lo,?_,hi,limit,hash.symm,?_,idx.symm,?_,?_⟩
  · rw [fr.extent.1,data,len]
  · rw [← hash]
    exact Nat.mod_lt _ (by decide)
  · rw [← idx]
    exact Nat.mod_lt _ (by decide)
  · simp [scalar,fr.2.1]

theorem stateKey_iff : stateKey f i = some key ↔
    Frame f i pathTag 2 ∧ 0 < keySize f i ∧ keySize f i + 41 = size f i ∧
    alpha (keyWord f i % 256) = true ∧
    chars (keySize f i) (keyWord f i) = some key.toList := by
  simp [stateKey,and_assoc]
  intro _ _ _ _
  constructor
  · rintro ⟨cs,readKey,rfl⟩
    simpa using readKey
  · exact fun got => ⟨_,got,String.ofList_toList⟩

theorem schema_iff : addressSchema f i = true ↔
    Frame f i schemaTag 0 ∧ size f i = 56 ∧
    part f.raw (body f i) 16 = 0x060500013156534b0000000000000008 := by
  simp [addressSchema]

theorem Frame.sameTag {other : Nat} (left : Frame f i s b) (right : Frame f i n other) : s = n := by
  obtain ⟨_,_,_,_,_,_,a,_⟩ := left
  obtain ⟨_,_,_,_,_,_,c,_⟩ := right
  exact a.symm.trans c

theorem separate (ok : decode f i = some x) :
    stateKey f i = none ∧ addressSchema f i = false := by
  have frame := (binding ok).1
  constructor
  · cases h : stateKey f i with
    | none => rfl
    | some key => exact False.elim ((by decide : bindingTag ≠ pathTag)
        (Frame.sameTag frame (stateKey_iff.mp h).1))
  · cases h : addressSchema f i with
    | false => rfl
    | true => exact False.elim ((by decide : schemaTag ≠ bindingTag)
        (Frame.sameTag (schema_iff.mp h).1 frame))

end SoraSwap.CodeBinding
