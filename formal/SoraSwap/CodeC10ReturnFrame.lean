/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnRecord

/-! Return-schema hash input and return-record framing for the compact
V1 layout. Type identifiers are compared with native serialization
for every dispatched shape. No collision assumption is needed. -/
namespace SoraSwap.CodeC10ReturnFrame
open CodeC10ReturnRecord (widths limit size frame restored restore schemaSize schemaBody)
open CodeC10DeliverySchema (Kind)
open NoritoChecksum (Bytes little field)

inductive TypeId where
  | schema | record

def identifier : TypeId → Bytes
  | .schema => [0xe2,0xdd,0x09,0xd8,0x75,0x65,0xab,0x3c,0xe3,0xfd,0xea,0x19,0x68,0x81,0x2e,0xd3]
  | .record => [0x7b,0x83,0x92,0xf4,0x9c,0xb6,0x42,0xa0,0x07,0xea,0x62,0x51,0x24,0x2d,0xd1,0xae]

def header (id : TypeId) (body : Bytes) :=
  [0x4e,0x52,0x54,0x30,0,0] ++ identifier id ++ [0] ++ little 8 body.length ++ field body ++ [2]

def schema (ks : List Kind) := header .schema (schemaBody ks) ++ schemaBody ks
def domain := ClientEcho.utf8 "KOTODAMA_ENTRYPOINT_RETURN_SCHEMA_V1" ++ [0]
def material (ks : List Kind) := domain ++ schema ks
def digest (ks : List Kind) := PayloadHash.signing (material ks)

def record (ks : List Kind) (xs : List Bytes) :=
  let h := digest ks
  frame (header .record (frame [] h xs)) h xs

theorem headerSize (id : TypeId) (body : Bytes) : (header id body).length = 40 := by
  have len : (identifier id).length = 16 := by cases id <;> rfl
  simp [header,len,NoritoChecksum.length,NoritoChecksum.field_size]

theorem schemaLength (ks : List Kind) : (schema ks).length = schemaSize ks := by
  rw [schema,List.length_append,headerSize,schemaSize]

theorem hashLength (ks : List Kind) : (digest ks).length = 32 :=
  PayloadHash.signing_length _

theorem recordLength (ks : List Kind) (xs : List Bytes) :
    (record ks xs).length = size (widths xs) :=
  CodeC10ReturnRecord.length (headerSize ..) (hashLength ks) xs

theorem recovered (ks : List Kind) {xs : List Bytes} (ok : size (widths xs) ≤ limit) :
    restore (record ks xs) = (digest ks,xs) :=
  restored (headerSize ..) (hashLength ks) ok

theorem ordered {a b : List Kind} {xs ys : List Bytes}
    (left : size (widths xs) ≤ limit) (right : size (widths ys) ≤ limit)
    (equal : record a xs = record b ys) : digest a = digest b ∧ xs = ys := by
  have eq := congrArg restore equal
  rw [recovered a left,recovered b right] at eq
  exact Prod.mk.inj eq

end SoraSwap.CodeC10ReturnFrame
