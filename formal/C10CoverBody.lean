/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverBrowser


/-! Verify both signatures independently, then check the complete
one-delivery credential trace for the published test controller. -/
namespace CoverPayment
open SoraSwap
open SignedExample (sha pk)
open SignatureEncoding (encode)
open SignerTimeline (Population Event)


set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def bodyDigest : List UInt8 := [
  224,187,190,92,67,5,243,27,184,166,87,143,
  104,150,212,88,182,71,111,150,44,163,24,242,
  102,51,13,98,100,201,134,100]

-- Expose the long Base64 field before hashing so the kernel can use
-- the list of emitted characters without round-tripping through UTF-8.
private def render (base64 : List Char) : List UInt8 :=
  let middle := BodyCodec.quote "transaction_payload_b64" ++
    ':' :: '"' :: (base64.flatMap BodyCodec.escape ++ ['"'])
  let members := [BodyCodec.member ("authority",account),
    BodyCodec.member ("contract_address",address),
    BodyCodec.member ("creation_time_ms","100"),BodyCodec.member ("entrypoint",method),
    BodyCodec.member ("fee_payment",BrowserExample.writeFee BrowserExample.initial),
    BodyCodec.member ("payload",args),
    BodyCodec.member ("public_key_hex",String.ofList ((submission.pub.toList.drop 6).map Char.toLower)),
    BodyCodec.member ("signature_b64",SignatureEncoding.encode inner),
    middle, BodyCodec.member ("transaction_ttl_ms","900000")]
  ('{' :: ([','].intercalate members ++ ['}'])).flatMap String.utf8EncodeChar

private def stream := render (SignatureEncoding.emit payload)

private theorem written : body = stream := by
  have back : render (SignatureEncoding.encode payload).toList = stream := by
    rw [SignatureEncoding.encode,String.toList_ofList]
    rfl
  rw [body,BodyBytes.serialized,← back]
  rfl

theorem hashed : sha body = bodyDigest := by
  rw [written]
  decide +kernel

end CoverPayment
