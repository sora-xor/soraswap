/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOwnerDelivery
import SoraSwap.BodyBytes

/-! Reconstruct the simulated owner request and evaluate its actual SHA-256. -/
namespace SoraSwap.NativeHttpBody
open SignedExample (sig)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def identifier : List UInt8 :=
  [4,1,232,232,133,121,60,248,248,201,180,139,44,6,65,76,202,220,140,169,73,10,190,47,173,
   121,124,121,110,1,4,225,119,83,97,86,214,166,45,146,48,19,136,44,35,7,188,72,110,16]

def label := "testQｺK1ｽevヰhﾄヰKｱCﾀpFﾊsｾW3mヱSPJﾚqｦﾖｾB2ﾉｿWeﾔﾊhpﾒfQqﾓｷScｺｽｶdﾜﾖｽﾇﾂYQFBX1"

theorem key : AccountHeader.identifier SignedExample.pk.val = identifier := by
  decide +kernel

theorem authority : NativeOwnerDelivery.account = label := by
  rw [NativeOwnerDelivery.account,Authority.Projection.authority,key]
  decide +kernel

def original (who : String) : Submission.Fields :=
  fun k => if k = "authority" then some who else BrowserExample.call.original k

theorem replaced :
    NativeOwnerDelivery.call.original = original NativeOwnerDelivery.account := by
  funext k
  unfold original
  split
  · subst k; rfl
  · rename_i ne
    change (NativeOwnerDelivery.make _).original k = (BrowserExample.make _ _).original k
    unfold BrowserSubmission.Input.original
    split <;> first | contradiction | rfl

def encoded (who : String) :=
  BodyCodec.encode (Submission.assemble (DetachedSigning.Projection.parts
    { BrowserExample.call with original := original who } sig))

def size : List Char → Nat
  | [] => 0
  | c :: cs => c.utf8Size + size cs

theorem count (cs : List Char) : (String.ofList cs).utf8ByteSize = size cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [String.ofList_cons,String.utf8ByteSize_append,
      String.utf8ByteSize_singleton,ih,size]

theorem length : NativeOwnerDelivery.body.length = 700 := by
  unfold NativeOwnerDelivery.body NativeOwnerDelivery.submitted
    DetachedSigning.Projection.parts
  rw [replaced]
  change (encoded NativeOwnerDelivery.account).length = 700
  rw [authority,encoded,BodyCodec.encode,Array.length_toList,ByteArray.size_data]
  change (String.ofList _).utf8ByteSize = 700
  rw [count]
  decide +kernel

def bodyHash : List UInt8 :=
  [0x58, 0xf9, 0xc0, 0x41, 0xcb, 0x00, 0x77, 0xac,
   0xbc, 0x77, 0xb4, 0x7e, 0x5c, 0xd1, 0x9e, 0x71,
   0x88, 0x80, 0x1c, 0x3f, 0x0b, 0x3c, 0x83, 0x3c,
   0x40, 0xc7, 0xcd, 0x2c, 0x73, 0xda, 0x9a, 0xea]

theorem digest : SignedExample.sha NativeOwnerDelivery.body = bodyHash := by
  unfold NativeOwnerDelivery.body NativeOwnerDelivery.submitted
    DetachedSigning.Projection.parts
  rw [replaced]
  change SignedExample.sha (encoded NativeOwnerDelivery.account) = bodyHash
  rw [authority,encoded,BodyBytes.serialized]
  decide +kernel

end SoraSwap.NativeHttpBody
