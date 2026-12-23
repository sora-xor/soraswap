/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NoritoChecksum
import SoraSwap.PayloadHash

/-! V1 pointer atoms. The prefix carries a big-endian type and length. The final 32 bytes are the marked hash of the payload. -/
namespace SoraSwap.PointerEnvelope

open NoritoChecksum (Bytes)
open SeedHash (encode decode encode_length decode_encode)

def header (tag n : Nat) := encode 2 tag ++ [1] ++ encode 4 n
def wrap (tag : Nat) (bs : Bytes) :=
  header tag bs.length ++ (bs ++ PayloadHash.signing bs)

def extract (raw : Bytes) :=
  (decode (raw.take 2), (raw.drop 7).take (raw.length - 39))

def Fits (tag : Nat) (bs : Bytes) := tag < 256^2 ∧ bs.length < 256^4

def parse (raw : Bytes) : Option (Nat × Bytes) :=
  let p := extract raw
  if p.1 < 256^2 ∧ p.2.length < 256^4 ∧ wrap p.1 p.2 = raw then some p else none

variable {tag other : Nat} {bs cs raw : Bytes}

theorem width (tag n : Nat) : (header tag n).length = 7 := by
  simp [header,encode_length]

theorem length (tag : Nat) (bs : Bytes) : (wrap tag bs).length = 39 + bs.length := by
  simp only [wrap,List.length_append,width,PayloadHash.signing_length]
  omega

theorem recovered (ok : tag < 256^2) (bs : Bytes) : extract (wrap tag bs) = (tag,bs) := by
  have h : 39 + bs.length - 39 = bs.length := by omega
  rw [extract,length,h,wrap,List.drop_left' (width ..),List.take_left]
  rw [header,List.append_assoc,List.append_assoc,List.take_left' (encode_length 2 tag),decode_encode ok]

theorem exact : parse raw = some (tag,bs) ↔ Fits tag bs ∧ wrap tag bs = raw := by
  constructor
  · unfold parse
    dsimp only
    split
    · rename_i yes
      intro eq
      rw [Option.some.inj eq] at yes
      exact ⟨⟨yes.1,yes.2.1⟩,yes.2.2⟩
    · simp
  · rintro ⟨⟨t,h⟩,rfl⟩
    rw [parse,recovered t]
    exact ite_eq_left ⟨t,h,rfl⟩

theorem unique (a : Fits tag bs) (b : Fits other cs) :
    wrap tag bs = wrap other cs ↔ tag = other ∧ bs = cs := by
  constructor
  · intro eq
    have same := congrArg extract eq
    rw [recovered a.1,recovered b.1] at same
    exact Prod.mk.inj same
  · rintro ⟨rfl,rfl⟩; rfl

theorem checked (ok : parse raw = some (tag,bs)) :
    Fits tag bs ∧ SeedHash.decode ((raw.drop 3).take 4) = bs.length ∧
    ∃ h, PayloadHash.Conforms bs h ∧
      raw = header tag bs.length ++ (bs ++ DetachedSigning.Projection.mark h) := by
  obtain ⟨fits,rfl⟩ := exact.mp ok
  refine ⟨fits,?_,_,(PayloadHash.exact ..).mpr ⟨?_,rfl⟩,rfl⟩
  · have three : (encode 2 tag ++ [1]).length = 3 := by simp [encode_length]
    rw [wrap,header,List.append_assoc,List.drop_left' three,List.take_left' (encode_length ..),
      decode_encode fits.2]
  · exact Nat.lt_trans fits.2 (by decide)

end SoraSwap.PointerEnvelope
