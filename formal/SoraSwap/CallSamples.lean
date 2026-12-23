/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallFrame
import SoraSwap.MixedSamples

/-! Public examples of the bare invocation and the enclosing executable. -/
namespace SoraSwap.CallSamples

open AssetPayload (Fields)
open NoritoChecksum (Bytes)

def image (root : String) :=
  let suffix := root.toList.reverse.dropWhile (· != '.')
  ClientEcho.utf8 ("synthetic:" ++ String.ofList suffix.tail.reverse)

def live (chain : UInt16) (root : String) (fields : Fields) (address : String)
    (code invocation executable : Bytes) :=
  (AssetSignatures.all.find? fun s => s.root == root).any fun s =>
    (AssetValues.decode fields s.params).any fun vs =>
      (MixedRecord.build IdentifierSamples.profile chain s.params vs).any fun args =>
        let x : CallFrame.Call := ⟨address,code,String.ofList (root.toList.reverse.takeWhile (· != '.')).reverse,args⟩
        decide (CallArtifact.code (image root) = code) &&
          decide (CallFrame.invocation x = invocation) && decide (CallFrame.executable x = executable)

end SoraSwap.CallSamples
