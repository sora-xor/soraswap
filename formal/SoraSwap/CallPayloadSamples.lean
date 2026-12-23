/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallPayload
import SoraSwap.CallSamples

/-! Construct the nine bare fields, signing preimage and external entrypoint from public examples. -/
namespace SoraSwap.CallPayloadSamples

open NoritoChecksum (Bytes)
open AssetPayload (Fields)
open CallPayload (Parts bare transactionId)

def term (r : Nat × String × Nat × Nat) : PayloadCharge.Terms :=
  ⟨r.1,r.2.1,r.2.2.1,r.2.2.2⟩

def withProfile (profile : IdSyntax.Profile) (chain : UInt16) (root : String) (fields : Fields) (address : String)
    (network authority : Bytes) (created ttl gas : Nat) (rows : List (Nat × String × Nat × Nat))
    (fee metadata raw message id : Bytes) :=
  (AssetSignatures.all.find? fun s => s.root == root).any fun s =>
    (AssetValues.decode fields s.params).any fun vs =>
      (MixedRecord.build profile chain s.params vs).any fun args =>
        let method := String.ofList (root.toList.reverse.takeWhile (· != '.')).reverse
        let x : CallFrame.Call := ⟨address,CallArtifact.code (CallSamples.image root),method,args⟩
        let y : Parts := ⟨network,authority,created,CallFrame.executable x,ttl,fee,metadata⟩
        decide (PayloadFee.build gas (rows.map term) = some fee) &&
          decide (PayloadMetadata.build x fields = metadata) && decide (bare y = raw) &&
          decide (PayloadHash.signing raw = message) && decide (transactionId raw = id)

def live := withProfile IdentifierSamples.profile

end SoraSwap.CallPayloadSamples
