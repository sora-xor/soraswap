/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityAuthority
import SoraSwap.CompactField

/-! Canonical Norito frames used by ordinary numeric-asset authorizations.
Fields inside tuples have compact sizes. The stream of transfer frames
uses a separate fixed-width little-endian length on each frame. -/
namespace SoraSwap.PurposeWire
open StateRoot (Bytes)
open NoritoChecksum (little read field)
open CompactField (pack)

inductive Kind where
  | supply | debit | tx | source | control | account | legs
  deriving DecidableEq

def schema : Kind → Bytes
  | .supply => [0xb2,0x9b,0x59,0xcd,0x43,0xf7,0xbe,0x1c,0x60,0xc7,0x7a,0xcb,0xac,0x8b,0xdb,0x59]
  | .debit => [0x6e,0x01,0x84,0x76,0x89,0x17,0x63,0x1a,0x4b,0xea,0x2e,0x09,0xac,0xa9,0x92,0x75]
  | .tx => [0x92,0x42,0x9f,0xe2,0xc0,0xf0,0x1e,0x28,0x0f,0xcd,0xbc,0x3c,0xf7,0x74,0x22,0x5f]
  | .source => [0x86,0x2a,0x7d,0x77,0x07,0x5d,0x4d,0x23,0xff,0x6c,0x12,0x61,0xdb,0x02,0x78,0x11]
  | .control => [0x27,0x01,0x51,0xd3,0xf0,0x6b,0x44,0x3e,0x3a,0x54,0xd5,0x75,0xda,0xb4,0xce,0xce]
  | .account => [0x60,0xe8,0x14,0x73,0xae,0xd0,0xa1,0x27,0x6f,0x1c,0x57,0x76,0xd0,0xf6,0x9c,0x38]
  | .legs => [0x9b,0x06,0x68,0x74,0xed,0x19,0xf3,0x6a,0x0d,0xfe,0xe9,0x9a,0x59,0x8d,0xb7,0x80]

def flags (k : Kind) : UInt8 := if k = .account then 0 else 2

def header (k : Kind) (bs : Bytes) : Bytes :=
  [0x4e,0x52,0x54,0x30,0,0] ++ schema k ++ [0] ++ little 8 bs.length ++ field bs ++ [flags k]

def frame (k : Kind) (bs : Bytes) := header k bs ++ bs
def tuple (fields : List Bytes) := fields.flatMap pack
def bounded (fields : List Bytes) := fields.all fun x => decide (x.length < 16384)
def sized (xs : List Bytes) := xs.all fun x => decide (x.length < 256^8)
def delimit (bs : Bytes) := little 8 bs.length ++ bs
def stream (xs : List Bytes) := xs.flatMap delimit

def split (bs : Bytes) :=
  let len := read (bs.take 8)
  ((bs.drop 8).take len,(bs.drop 8).drop len)

def parse : Nat → Bytes → List Bytes
  | 0,_ => []
  | n+1,bs => (split bs).1 :: parse n (split bs).2

variable {k : Kind} {x y : Bytes} {xs ys : List Bytes}

theorem width (k : Kind) (x : Bytes) : (header k x).length = 40 := by
  have fixed : (schema k).length = 16 := by cases k <;> decide
  simp [header,fixed,NoritoChecksum.length,NoritoChecksum.field_size]

theorem payload (eq : frame k x = frame k y) : x = y :=
  (List.append_inj eq ((width k x).trans (width k y).symm)).2

theorem tuple_same (a : bounded xs = true) (b : bounded ys = true)
    (len : xs.length = ys.length) (same : tuple xs = tuple ys) : xs = ys := by
  simp only [bounded,List.all_eq_true,decide_eq_true_eq] at a b
  exact (CompactField.sequence a).symm.trans (by
    change CompactField.loop xs.length (tuple xs) = ys
    rw [same,len]
    exact CompactField.sequence b)

theorem separated (ok : x.length < 256^8) (rest : Bytes) :
    split (delimit x ++ rest) = (x,rest) := by
  simp only [split,delimit,List.append_assoc,List.take_left' (NoritoChecksum.length ..),
    List.drop_left' (NoritoChecksum.length ..),NoritoChecksum.roundtrip ok,
    List.take_left,List.drop_left]

theorem restored (ok : sized xs = true) : parse xs.length (stream xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x more ih =>
    simp only [sized,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [List.length_cons,parse,stream,List.flatMap_cons,separated ok.1]
    exact congrArg (x :: ·) (ih ok.2)

theorem unique (a : sized xs = true) (b : sized ys = true)
    (len : xs.length = ys.length) (same : stream xs = stream ys) : xs = ys := by
  exact (restored a).symm.trans (by rw [len,same,restored b])

end SoraSwap.PurposeWire
