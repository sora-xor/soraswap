/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherAuthorization
import SoraSwap.ManifestCases

/-! Witnesses use the synthetic two-component quote and public signing
fixture. The diagnostic file has a separate identity from the key. -/
namespace SoraSwap.PublisherCases

open ManifestCases (session key events ready job tools quote coin)
open KeyContinuityExamples (stage stamp)
open PublisherCleanup (Target Plan Probe)
open PublisherCapture (Capture submit release)
open PrivateCleanup (Removed)

def target : Target := ⟨"key.d4.i7",(stage key).initial⟩

def cleanup (ok : Bool) : Probe :=
  let path := (stage key).path
  .observed ⟨path,path,path,ok,true⟩

def replacement : Probe :=
  let other := {(stage key).path with ino := (stage key).path.ino + 1}
  .observed ⟨other,other,other,true,true⟩

def direct : Plan := ⟨cleanup true,.refused⟩
def recovered : Plan := ⟨cleanup false,cleanup true⟩
def gone : Plan := ⟨.missing,.refused⟩

def capture : Capture :=
  let f := {stamp 0 1 with ino := 8}
  ⟨[],[],true,0,⟨none,none,[]⟩,⟨id,id,id⟩,⟨"stderr.d4.i8",f⟩,
    ⟨.observed ⟨f,f,f,true,true⟩,.refused⟩⟩

def retired (p : Plan) :=
  Removed session.user (ManifestCustody.stage session
    (PublisherCustody.trace session (stage key) events target.name p))

theorem proceeded (p : Plan) (ok : PublisherCleanup.result session.user target p = .first) :
    (submit session events capture target p).advance = true := by
  rw [PublisherCapture.waited,ok]
  exact ⟨rfl,ManifestCases.proceeded⟩

theorem difference :
    (submit session events capture target direct).advance = true ∧ retired direct ∧
    (submit session events capture target gone).advance = true ∧ ¬retired gone := by
  refine ⟨proceeded _ rfl,(PublisherCustody.retired ready).mpr ?_,
    proceeded _ rfl,mt (PublisherCustody.retired ready).mp ?_⟩ <;> decide +kernel

theorem replaced :
    PublisherCleanup.result session.user target ⟨cleanup false,replacement⟩ = .unconfirmed ∧
    PublisherCleanup.call session.user target replacement = false ∧
    ¬ retired ⟨cleanup false,replacement⟩ := by
  refine ⟨rfl,?_,mt (PublisherCustody.retired ready).mp ?_⟩ <;> decide +kernel

theorem already_sent :
    (∃ post, ManifestReceipt.attempt session events tools job quote = some post ∧
      ManifestFees.total coin post.payload.fee.limits = 9) ∧
    retired recovered ∧ (submit session events capture target recovered).advance = false ∧
    (submit session events capture target recovered).credentials = 2 := by
  obtain ⟨post,sent,_,_,_,limit⟩ := ManifestCases.posted
  refine ⟨⟨post,sent,limit⟩,(PublisherCustody.retired ready).mpr ?_,
    PublisherCapture.failed_key ?_,?_⟩ <;> decide +kernel

theorem partial_read (out err : SigningFiles.Bytes) (p : Plan) :
    let failed := {capture with stdout := out, stderr := err, readOK := false}
    release session events failed target p = none ∧
    (submit session events failed target p).advance = false := by
  exact PublisherCapture.blocked (.inl rfl)

theorem token : PublisherToken.Valid "ABCXYZ" ∧
    PrivateToken.token (PublisherToken.Projection.stage "ABCXYZ") = some "ABCXYZ" := by
  have ok : PublisherToken.Valid "ABCXYZ" := by
    simp [PublisherToken.Valid,ClientEcho.utf8]
    <;> decide +kernel
  exact ⟨ok,PublisherTokenFile.scanned ok⟩

end SoraSwap.PublisherCases
