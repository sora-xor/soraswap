/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SigningKeys

/-!
Canonical single-key Ed25519 account header. The compression function is
adapted from Iroha's formal/lean/Sumeragi/ApplyHeader.lean (Apache-2.0).
The account uses BLAKE2b with a 48-byte output and 16-byte personalization.
The cumulative counter here covers the bounded account preimages (at most
65541 bytes), and only a 36-byte preimage is used by the HTTP builder.
-/
namespace SoraSwap.AccountHeader

open SigningFiles

private def iv : Array UInt64 := #[
  0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,
  0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179]

private def sigma : Array (Array Nat) := #[
  #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], #[14,10,4,8,9,15,13,6,1,12,0,2,11,7,5,3],
  #[11,8,12,0,5,2,15,13,10,14,3,6,7,1,9,4], #[7,9,3,1,13,12,11,14,2,6,5,10,4,0,15,8],
  #[9,0,5,7,2,4,10,15,14,1,11,12,6,8,3,13], #[2,12,6,10,0,11,8,3,4,13,7,5,15,14,1,9],
  #[12,5,1,15,14,13,4,10,0,7,6,3,9,2,8,11], #[13,11,7,14,12,1,3,9,5,0,15,4,8,6,2,10],
  #[6,15,14,9,11,3,0,8,12,2,13,7,1,4,10,5], #[10,2,8,4,7,6,1,5,15,11,9,14,3,12,13,0]]

private def rotate (x byBits : UInt64) := (x >>> byBits) ||| (x <<< (64 - byBits))

private def mix (v : Array UInt64) (a b c d : Nat) (x y : UInt64) :=
  let va := v[a]! + v[b]! + x
  let vd := rotate (v[d]! ^^^ va) 32
  let vc := v[c]! + vd
  let vb := rotate (v[b]! ^^^ vc) 24
  let va := va + vb + y
  let vd := rotate (vd ^^^ va) 16
  let vc := vc + vd
  let vb := rotate (vb ^^^ vc) 63
  (((v.set! a va).set! b vb).set! c vc).set! d vd

private def round (message : Array UInt64) (index : Nat) (v : Array UInt64) :=
  let s := sigma[index % 10]!
  let g := fun v a b c d i => mix v a b c d message[s[i]!]! message[s[i+1]!]!
  let v := g v 0 4 8 12 0
  let v := g v 1 5 9 13 2
  let v := g v 2 6 10 14 4
  let v := g v 3 7 11 15 6
  let v := g v 0 5 10 15 8
  let v := g v 1 6 11 12 10
  let v := g v 2 7 8 13 12
  g v 3 4 9 14 14

private def compress (h : Array UInt64) (bytes : Bytes) (count : Nat) (last : Bool) :=
  let data := bytes.toArray
  let word := fun (i : Nat) => (List.range 8).foldl (fun (w : UInt64) j =>
    w ||| ((data[i*8+j]?.getD 0).toUInt64 <<< (8*j).toUInt64)) 0
  let m := ((List.range 16).map word).toArray
  let v := (h ++ iv).set! 12 (iv[4]! ^^^ count.toUInt64)
  let v := if last then v.set! 14 (~~~iv[6]!) else v
  let final := (List.range 12).foldl (fun state i => round m i state) v
  ((List.range 8).map (fun i => h[i]! ^^^ final[i]! ^^^ final[i+8]!)).toArray

private def word (bytes : Bytes) : UInt64 :=
  (List.range 8).foldl (fun (w : UInt64) j =>
    w ||| ((bytes[j]?.getD 0).toUInt64 <<< (8*j).toUInt64)) 0

def blake (person input : Bytes) : Bytes :=
  let h := iv.set! 0 (iv[0]! ^^^ 0x01010030)
  let h := h.set! 6 (iv[6]! ^^^ word person)
  let h := h.set! 7 (iv[7]! ^^^ word (person.drop 8))
  let blocks := (input.length - 1) / 128 + 1
  let h := (List.range blocks).foldl (fun state i =>
    compress state ((input.drop (128*i)).take 128) (min (128*(i+1)) input.length) (i+1 == blocks)) h
  (List.range 48).map fun i =>
    (h[i/8]! >>> (8*(i%8)).toUInt64).toUInt8

def personal := "iroha:acct:id:v1".toUTF8.data.toList

def preimage (pk : Bytes) : Bytes := [4, 0, 1, 32] ++ pk

def identifier (pk : Bytes) : Bytes := [4, 1] ++ blake personal (preimage pk)

def hex (id : Bytes) := String.ofList ("0x".toList ++ SigningKeys.digits false id)

def encode (pk : Bytes) := hex (identifier pk)

theorem digest_size (p b : Bytes) : (blake p b).length = 48 := by
  simp only [blake, List.length_map, List.length_range]

theorem id_size (pk : Bytes) : (identifier pk).length = 50 := by
  rw [identifier, List.length_append, digest_size]
  rfl

theorem size (pk : Bytes) : (encode pk).toList.length = 102 := by
  rw [encode, hex, String.toList_ofList, List.length_append,
    (SigningKeys.decode_digits false _).2, id_size]
  rfl

theorem hex_injective {x y : Bytes} (eq : hex x = hex y) : x = y := by
  have same := congrArg String.toList eq
  simp only [hex, String.toList_ofList] at same
  have body := List.append_cancel_left same
  apply Option.some.inj
  rw [← (SigningKeys.decode_digits false x).1, body, (SigningKeys.decode_digits false y).1]

theorem encode_iff {x y : Bytes} :
    encode x = encode y ↔ blake personal (preimage x) = blake personal (preimage y) := by
  constructor
  · intro same
    have ids : identifier x = identifier y := hex_injective same
    unfold identifier at ids
    exact List.append_cancel_left ids
  · intro same
    rw [encode, encode, identifier, identifier, same]

end SoraSwap.AccountHeader
