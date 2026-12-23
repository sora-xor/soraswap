/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverAutomatic
import NativeC10ReceiptOutput

namespace CoverPayment
open SoraSwap
open GuestCover (guest payment observation)
open CodeC10GuestDisclosure (contents)
open CodeC10IntervalOutput (Protected)
open IdentifierSamples (profile)
open NativeC10ReceiptOutput (Plan render)
open NativeC10Privacy (View Slice)
open ClientEcho (Credentials utf8)
open SigningFiles (Bytes)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 27000000

def zeros : Bytes := List.replicate 8 0

theorem rootBytes : guest.done.map contents = some zeros := by decide +kernel

def modelCodecs : ResponseTokens.Codecs := ⟨id,id,id⟩

def localCredentials : Credentials :=
  ⟨some (SigningKeys.encode .secret true SignedExample.sk),some ("user","opaque"),[]⟩

def shown : Bytes := utf8 "0" ++ (zeros ++ utf8 "K")

set_option maxHeartbeats 90000000 in
theorem checkedBytes :
    CodeC10Intervals.check modelCodecs localCredentials [sent] [] [] shown = true := by
  decide +kernel

end CoverPayment
