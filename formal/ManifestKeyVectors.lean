/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestKey
import SoraSwap.SignedExample

/- Offline differential runner for the built-in RFC 8032 test inputs.
The public-half lookup is specialized to vector 1. The result checks
that the selected seed is also the seed of that vector. -/

open SoraSwap

def checkVector (s : String) : String :=
  let file := KeyContinuity.content s
  let loaded := ManifestKey.read (fun _ => SignedExample.pk) file
  let browser := SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey s)
  let token := PrivateToken.token file
  let bit (b : Bool) := if b then "1" else "0"
  String.intercalate " " [bit (loaded == some SignedExample.sk),bit browser.isSome,bit token.isSome]

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some s := (SigningKeys.Projection.decode line.trimAscii.toString.toList).bind PrivateRecord.chars
      | throw (IO.userError "expected a hex-encoded synthetic UTF-8 field")
    IO.println (checkVector s)
