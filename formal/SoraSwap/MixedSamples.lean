/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.MixedRecord
import SoraSwap.IdentifierSamples

/-! Compute the complete bytes from a public call fixture at its declared ABI. -/
namespace SoraSwap.MixedSamples

open AssetPayload (Fields)
open NoritoChecksum (Bytes)

def live (chain : UInt16) (root : String) (fields : Fields) (expected : Bytes) :=
  (AssetSignatures.all.find? fun s => s.root == root).any fun s =>
    (AssetValues.decode fields s.params).any fun vs =>
      decide (MixedRecord.build IdentifierSamples.profile chain s.params vs = some (some expected))

end SoraSwap.MixedSamples
