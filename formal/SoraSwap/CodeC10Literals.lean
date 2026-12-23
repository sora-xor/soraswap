/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Image
import SoraSwap.CodeRouteRecordABI

/-!
Read CNTR metadata and literal descriptors from the same C10 file whose
instruction boundary was certified. The compact row encodings, KSV1 tags
and numeric frame decoder are independent of the instruction encoding.
-/
namespace SoraSwap.CodeC10Literals
open CodeC10Image (File header layout)
open CodeC10Header (Header part next skip)
open CodeRouteRecord (signature seek)
open NoritoChecksum (little read crc)

def metadata (f : File) (n : Nat) : Option Header := do
  let h := header f
  guard (CodeC10Header.directory h ≤ f.offset ∧ f.offset ≤ f.size)
  let (field,_) ← next (← skip n (CodeC10Header.body h))
  return field

/-- Seek the one CS1 row at the given byte PC in the whole counted vector. -/
def callable (f : File) (shape : CodeQuoteIR.Shape) (args results : List NoritoChecksum.Bytes) : Bool :=
  match metadata f 9 with
  | none => false
  | some h =>
    let n := part h.raw 0 8
    args.length == shape.args && results.length == shape.results &&
      8 ≤ h.size && n ≤ h.size - 8 &&
      seek (shape.root * 4) (signature shape args results) n ⟨h.size - 8,h.raw >>> 64⟩ false

def base (f : File) := CodeC10Header.directory (header f)
def count (f : File) := part f.raw (base f + 4) 4
def first (f : File) := base f + 16 + 8 * count f
def stop (f : File) := first f + part f.raw (base f + 12) 4
def descriptor (f : File) (i : Nat) := base f + 16 + 8 * i
def kind (f : File) (i : Nat) := part f.raw (descriptor f i + 7) 1
def start (f : File) (i : Nat) := base f + part f.raw (descriptor f i) 7
def finish (f : File) (i : Nat) := if i + 1 = count f then stop f else start f (i + 1)

def Within (f : File) (i : Nat) :=
  layout f = true ∧ i < count f ∧ first f ≤ start f i ∧ start f i < finish f i ∧
    finish f i ≤ stop f ∧ stop f ≤ f.offset ∧ f.offset ≤ f.size

instance (f : File) (i : Nat) : Decidable (Within f i) := by unfold Within; infer_instance

def scalar (f : File) (i : Nat) : Option Nat :=
  if Within f i ∧ kind f i = 1 ∧ finish f i = start f i + 8 then
    some (part f.raw (start f i) 8)
  else none

def size (f : File) (i : Nat) := finish f i - (start f i + 39)
def data (f : File) (i : Nat) := start f i + 7
def body (f : File) (i : Nat) := data f i + 40
def payload (f : File) (i : Nat) := little (size f i) (part f.raw (data f i) (size f i))
def contents (f : File) (i : Nat) := little (size f i - 40) (part f.raw (body f i) (size f i - 40))

/-- Short pointer literals have a one-byte payload length after the
two-byte tag, version and three zero high bytes of the TLV length. -/
def literal (f : File) (i tag schema flags : Nat) :=
  Within f i ∧ kind f i = 0 ∧ 40 ≤ size f i ∧ size f i ≤ 128 ∧
    part f.raw (start f i) 6 = tag ∧ part f.raw (start f i + 6) 1 = size f i ∧
    part f.raw (data f i) 23 = schema ∧ part f.raw (data f i + 23) 8 = size f i - 40 ∧
    part f.raw (data f i + 39) 1 = flags ∧
    part f.raw (data f i + 31) 8 = (crc (contents f i)).toNat ∧
    part f.raw (data f i + size f i) 32 = read (PayloadHash.signing (payload f i))

instance (f : File) (i t s b : Nat) : Decidable (literal f i t s b) := by
  unfold literal; infer_instance

def schema (f : File) (i code : Nat) :=
  literal f i 0x010900 CodeBinding.schemaTag 0 ∧ size f i = 56 ∧
    part f.raw (body f i) 15 = 0x0500013156534b0000000000000008 ∧
    part f.raw (body f i + 15) 1 = code

instance (f : File) (i code : Nat) : Decidable (schema f i code) := by
  unfold schema; infer_instance

def named (f : File) (i tag schema : Nat) (name : String) :=
  let len := part f.raw (body f i) 1
  let key := part f.raw (body f i + 1) len
  literal f i tag schema 2 ∧ 0 < len ∧ size f i = len + 41 ∧
    CodeC10Header.alpha (key % 256) = true ∧
    (CodeC10Header.chars len key).map String.ofList = some name

instance (f : File) (i tag schema : Nat) (name : String) : Decidable (named f i tag schema name) := by
  unfold named; infer_instance

abbrev stateKey (f : File) (i : Nat) := named f i 0x010900 CodeBinding.pathTag
abbrev mapName (f : File) (i : Nat) := named f i 0x010300 0xb9a55edcd76073bc675b9ed2f46b3ab700003054524e

def numeric (f : File) (i : Nat) (v : NumericScalar.Scalar) :=
  let n := finish f i - start f i
  literal f i (0x010000 + 256 * NumericFrame.tag v.kind)
    (read ([0x4e,0x52,0x54,0x30,0,0] ++ NumericFrame.schema v.kind ++ [0])) 0 ∧
  NumericFrame.parse (little n (part f.raw (start f i) n)) = some v

instance (f : File) (i : Nat) (v : NumericScalar.Scalar) : Decidable (numeric f i v) := by
  unfold numeric; infer_instance

end SoraSwap.CodeC10Literals
