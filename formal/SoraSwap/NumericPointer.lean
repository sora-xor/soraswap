/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NumericStage

/-! Read the big-endian V1 pointer header, payload and digest in
order. The outer record uses little-endian lengths. It is a separate
wire format. Do not inspect the inner frame until the TLV is complete. -/
namespace SoraSwap.NumericPointer
open NumericScalar (Scalar Kind Valid)
open NoritoChecksum (Bytes)
open PointerEnvelope (Fits wrap)
open SeedHash (encode decode)

def word (n : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  if n ≤ bs.length then some (decode (bs.take n),bs.drop n) else none

def extract (bs : Bytes) : Option (Nat × Bytes) := do
  if bs.length < 39 then none else
    let (tag,tail) ← word 2 bs
    let rest ← NumericWire.expect [1] tail
    let (n,raw) ← word 4 rest
    if 7 + n + 32 = bs.length then
      let payload := raw.take n
      if raw.drop n = PayloadHash.signing payload then some (tag,payload) else none
    else none

def kind : Nat → Option Kind
  | 0x10 => some .quantity
  | 0x11 => some .integer
  | 0x12 => some .decimal
  | _ => none

def parse (bs : Bytes) : Option Scalar := do
  let (t,payload) ← extract bs
  let k ← kind t
  NumericStage.decode k payload

variable {n v t : Nat} {bs rest payload : Bytes} {x : Scalar} {k : Kind}

theorem consumed : word n bs = some (v,rest) ↔ v < 256^n ∧ bs = encode n v ++ rest := by
  unfold word
  constructor
  · split
    · rename_i le
      intro eq
      cases eq
      have good := SeedHash.exact_bytes (bs.take n)
      rw [List.length_take,Nat.min_eq_left le] at good
      exact ⟨good.1,by rw [good.2,List.take_append_drop]⟩
    · simp
  · rintro ⟨lt,rfl⟩
    rw [ite_eq_left (by simp [SeedHash.encode_length]),List.take_left' (SeedHash.encode_length n _),
      List.drop_left' (SeedHash.encode_length n _),SeedHash.decode_encode lt]

theorem extracted :
    extract bs = some (t,payload) ↔ Fits t payload ∧ wrap t payload = bs := by
  unfold extract
  constructor
  · split
    · simp
    · simp only [bind,Option.bind_eq_some_iff,Prod.exists,consumed,NumericWire.expected]
      rintro ⟨tag,tail,⟨lo,start⟩,rest,version,n,raw,⟨hi,size⟩,seen⟩
      split at seen
      · rename_i total
        split at seen
        · rename_i digest
          cases seen
          have length := congrArg List.length start
          simp only [version,size,List.length_append,List.length_cons,List.length_nil,
            SeedHash.encode_length] at length
          have len : (raw.take n).length = n := by rw [List.length_take]; omega
          refine ⟨⟨lo,by rw [len]; exact hi⟩,?_⟩
          rw [wrap,PointerEnvelope.header,len,← digest,List.take_append_drop,start,version,size]
          simp only [List.append_assoc]
        · contradiction
      · contradiction
  · rintro ⟨⟨small,bounded⟩,rfl⟩
    rw [PointerEnvelope.length,ite_eq_right (by omega)]
    simp only [bind,Option.bind_eq_some_iff,Prod.exists,consumed,NumericWire.expected]
    let tail := payload ++ PayloadHash.signing payload
    let rest := encode 4 payload.length ++ tail
    refine ⟨t,[1] ++ rest,⟨small,?_⟩,rest,rfl,_,tail,⟨bounded,rfl⟩,?_⟩
    · simp [wrap,PointerEnvelope.header,rest,tail,List.append_assoc]
    · rw [ite_eq_left (by omega)]
      simp [tail]

theorem known : kind t = some k ↔ t = NumericFrame.tag k := by
  cases k <;> unfold kind NumericFrame.tag <;> split <;> simp_all

theorem exact : parse bs = some x ↔ Valid x ∧ NumericFrame.envelope x = bs := by
  simp only [parse,bind,Option.bind_eq_some_iff,Prod.exists,extracted,known,NumericStage.exact]
  constructor
  · rintro ⟨_,_,⟨_,same⟩,_,rfl,valid,rfl,rfl⟩
    exact ⟨valid,same⟩
  · rintro ⟨valid,rfl⟩
    exact ⟨_,_,⟨NumericFrame.fits valid,rfl⟩,_,rfl,valid,rfl,rfl⟩

theorem same (bs : Bytes) : parse bs = NumericFrame.parse bs := by
  apply Option.ext
  intro x
  rw [exact,NumericFrame.exact]

end SoraSwap.NumericPointer
