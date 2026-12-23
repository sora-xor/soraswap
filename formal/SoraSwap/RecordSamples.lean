/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.RecordData

/-! Fixture encodings and executable comparisons for fully numeric signatures. The shared Iroha example also has one boolean and two blob pointers. -/
namespace SoraSwap.RecordSamples

open ClientEcho (utf8)
open NoritoChecksum (Bytes little)
open CompactField (pack vector)
open EntrySchema (leaf frame)
open EntryRecord (pointer)
open NumericFrame (envelope)
def agrees (bs : Bytes) (expected : Bytes) :=
  decide (bs = expected)

def fixtureFields :=
  [leaf "count" 0,leaf "exact_int" 0,leaf "exact_decimal" 1,leaf "exact_quantity" 2,
   leaf "active" 3,leaf "memo" 4,leaf "digest" 13]

def fixtureAtoms :=
  [pointer (envelope ⟨.integer,-7,0⟩),
   pointer (envelope ⟨.integer,2^200,0⟩),
   pointer (envelope ⟨.decimal,-12345678901234567890125,3⟩),
   pointer (envelope ⟨.quantity,123456789012345678900000000000000000000000000001,28⟩),
   little 4 1 ++ pack [1],
   pointer (PointerEnvelope.wrap 6 (utf8 "kotodama-v1")),
   pointer (PointerEnvelope.wrap 6 [0,1,2,254,255])]

def fixture (schemaFrame schemaHash recordFrame : Bytes) :=
  let schema := frame .schema (pack (vector fixtureFields))
  let h := PayloadHash.signing (EntrySchema.domain ++ schema)
  agrees schema schemaFrame && agrees h schemaHash &&
    agrees (EntryRecord.encode h fixtureAtoms) recordFrame

def live (root : String) (fields : AssetPayload.Fields) (schemaFrame schemaHash recordFrame : Bytes) :=
  (AssetSignatures.all.find? (fun s => s.root == root)).any fun s =>
    agrees (EntrySchema.encode s.params) schemaFrame && agrees (EntrySchema.hash s.params) schemaHash &&
      (AssetValues.decode fields s.params).any fun vs =>
        (RecordData.output s.params vs).any fun raw => agrees raw recordFrame

end SoraSwap.RecordSamples
