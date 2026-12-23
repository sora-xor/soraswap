/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BodyCodec
import SoraSwap.BodyHash

/-! Evaluate the exact JSON byte stream without building a nested array. -/
namespace SoraSwap.BodyBytes

theorem utf8 (cs : List Char) :
    (String.ofList cs).toUTF8.data.toList = cs.flatMap String.utf8EncodeChar := by
  rw [String.toUTF8_eq_toByteArray,String.toByteArray_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.utf8Encode_cons,List.utf8Encode_singleton,ByteArray.data_append,Array.toList_append,
      List.data_toByteArray,List.toList_toArray,ih,List.flatMap_cons]

def stream (f : Submission.Fields) :=
  ('{' :: BodyCodec.render (BodyCodec.members f BodyCodec.keys)).flatMap String.utf8EncodeChar

theorem serialized (f : Submission.Fields) : BodyCodec.encode f = stream f :=
  utf8 _

theorem exact (f : Submission.Fields) (hash : List UInt8) :
    BodyHash.Conforms (BodyCodec.encode f) hash ↔
      (stream f).length < 2^61 ∧ BodyHash.digest (stream f) = hash := by
  rw [serialized,BodyHash.exact]

end SoraSwap.BodyBytes
