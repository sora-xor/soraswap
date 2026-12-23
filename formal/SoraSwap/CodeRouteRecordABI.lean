/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteLiterals

/-!
The router's seventh CNTR field is the event descriptor vector. The
tenth is the vector of callable PCs, frame sizes and CS1 word roles.
Compare canonical encodings inside these fields, respecting each row
boundary. A matching byte sequence elsewhere in the file is irrelevant.
-/
namespace SoraSwap.CodeRouteRecord
open CodeImage (File)
open CodeHeader (Header part next skip)
open NoritoChecksum (Bytes little read)
open CodeQuoteIR (Shape)

def metadata (f : File) (n : Nat) : Option Header := do
  let len := part f.raw 80 8
  guard (97 + len ≤ f.offset ∧ f.offset ≤ f.size)
  let (field,_) ← next (← skip n ⟨len,part f.raw 97 len⟩)
  return field

def sameBytes (h : Header) (bs : Bytes) :=
  h.size == bs.length && h.raw == read bs

/-- Compact envelopes for the short, fixed descriptors below. -/
def sized (bs : Bytes) : Bytes :=
  if bs.length < 128 then bs.length.toUInt8 :: bs
  else (128 + bs.length % 128).toUInt8 :: (bs.length / 128).toUInt8 :: bs

def vector (rows : List Bytes) := little 8 rows.length ++ rows.flatMap sized

def identifier (s : String) := sized (s.toList.map (fun c => c.toNat.toUInt8))

def eventFields : List (String × UInt8) := [
  ("record_id",0),("amount_in",2),("amount_out",2),("min_out",2),("input_is_base",0)]

/-- Single event, hence ordinal zero. The first type node is a named
    struct with five fields. Its children are int/quantity leaf nodes. -/
def descriptor : Bytes :=
  let names := vector (eventFields.map (fun x => identifier x.1))
  let root := little 4 0 ++ sized (sized (identifier "DlmmRouter::swap_executed") ++ sized names)
  let leaves := eventFields.map fun x => little 4 5 ++ sized (little 4 x.2.toNat)
  vector [sized (identifier "swap_executed") ++ sized (sized (vector (root :: leaves)))]

def declared (f : File) :=
  match metadata f 6 with
  | some h => sameBytes h descriptor
  | none => false

def roles (tags : List Bytes) : Bytes :=
  [0x43,0x53,0x31,0] ++ little 8 tags.length ++ tags.flatten

def signature (shape : Shape) (args results : List Bytes) :=
  sized (little 8 (shape.root * 4)) ++ sized (little 4 shape.bytes) ++
    sized (roles args) ++ sized (roles results)

/-- Examine the complete counted table. The selected PC must occur once. -/
def seek (pc : Nat) (row : Bytes) : Nat → Header → Bool → Bool
  | 0, h, found => h.size == 0 && found
  | n+1, h, found =>
    match next h with
    | none => false
    | some (entry,rest) =>
      match next entry with
      | none => false
      | some (addr,_) =>
        if addr.size != 8 then false
        else if addr.raw == pc then
          !found && sameBytes entry row && seek pc row n rest true
        else seek pc row n rest found

def callable (f : File) (shape : Shape) (args results : List Bytes) : Bool :=
  match metadata f 9 with
  | none => false
  | some h =>
    let n := part h.raw 0 8
    args.length == shape.args && results.length == shape.results &&
      8 ≤ h.size && n ≤ h.size - 8 &&
      seek (shape.root * 4) (signature shape args results) n ⟨h.size - 8,h.raw >>> 64⟩ false

def shape : Shape := ⟨1269,96,5,1⟩

def recordABI (f : File) :=
  callable f shape [[5,7],[5,0],[5,2],[5,2],[5,2]] [[6]]

end SoraSwap.CodeRouteRecord
