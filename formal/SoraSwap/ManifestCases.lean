/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestReceipt
import SoraSwap.KeyContinuityExamples

/-!
Synthetic manifest with the public RFC 8032 test vector. The mock
signatures distinguish the draft and final payloads. The account
digest, serialization and request signature are fixture functions.
-/
namespace SoraSwap.ManifestCases

open ManifestSigning (Job Tools submit Post)
open ManifestFees (Charge Quote validate)
open SignedExample (sk pk network)
open KeyContinuity (content written)
open KeyContinuityExamples (stage staged)
open SigningFiles (Bytes)
open ManifestReceipt (attempt)

def session : ManifestCustody.Session := ⟨9,3,4,4,4⟩
def key := PrivateRecord.text sk
def events : List FileCustody.Action :=
  [.link,.unlink,.append ⟨9,3⟩ ((content key).take 6),.acquire ⟨12,4⟩ true,
    .read ⟨12,4⟩ 0 6,.append ⟨12,4⟩ [17],.append ⟨9,3⟩ ((content key).drop 6),.close ⟨9,3⟩]

def tools : Tools :=
  ⟨fun _ => pk,fun _ _ => List.replicate 48 77,id,
    fun p publicKey => p.registration.manifest ++ publicKey.val,
    fun _ p => some (if p.fee.limits.isEmpty then [1] else [2]),fun _ _ => some [3],
    fun p publicKey signature => p.registration.manifest ++ publicKey.val ++ signature⟩

def idBytes : Bytes := [4,1] ++ List.replicate 48 77
def job : Job :=
  ⟨⟨network,idBytes,[1,2,3],[]⟩,
   ⟨"https","example.invalid","",none,none,none,
     PrivateRecord.utf8 "/v1/fees/quote",PrivateRecord.utf8 "/v1/sorafs/pin/register"⟩,
   7,[33,126]⟩

def coin := PrivateRecord.utf8 "xor#universal"
def charges : List Charge := [⟨.nexus,coin,7⟩,⟨.pipelineGas,coin,2⟩]
def quote : Quote := ⟨⟨none,none,charges⟩,1,charges,[],.account idBytes,none⟩

theorem ready : ManifestCustody.Ready session key (stage key) events := by
  exact ⟨staged key (by decide +kernel),rfl,rfl⟩

theorem loaded : ManifestKey.read tools.derive (content key) = some sk := by
  rw [ManifestKey.selected]
  apply InlineAdmission.read_iff.mpr
  exact ⟨⟨157,List.mem_cons_self,by decide⟩,.inl (.inl (by decide +kernel))⟩

theorem posted : ∃ p, attempt session events tools job quote = some p ∧
    p.signature = [2] ∧ p.ask.signature = [3] ∧ p.witness = pk ∧
    ManifestFees.total coin p.payload.fee.limits = 9 := by
  refine ⟨ManifestSigning.envelope tools job pk
    ⟨ManifestSigning.message tools job pk,idBytes,pk,[3]⟩ quote.intent [2],?_,rfl,rfl,rfl,by decide⟩
  rw [ManifestReceipt.post_iff ready,(KeyContinuity.emitted ready.1).1]
  exact ⟨sk,loaded,rfl⟩

theorem refused (raw : Bytes) :
    submit tools job raw {quote with source := .account [8]} = none ∧
    submit tools job raw {quote with components := charges.reverse} = none ∧
    submit tools job raw {quote with components := [⟨.nexus,coin,8⟩,⟨.pipelineGas,coin,2⟩]} = none ∧
    submit tools job raw {quote with intent.gas := some 1} = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> apply ManifestSigning.refusal <;>
    rw [← ManifestFees.exact] <;> decide

theorem rejection (raw : Bytes) :
    submit tools job raw {quote with intent.limits := charges.reverse, components := charges.reverse} =
      none := by
  apply ManifestSigning.refusal
  rw [← ManifestFees.exact]
  decide

theorem refused_scan (output : ManifestReceipt.Output) :
    ManifestReceipt.waitForPin output (some (content (" " ++ key))) = false ∧
    ManifestKey.read tools.derive (content (" " ++ key)) = some sk := by
  have noToken : PrivateToken.token (content (" " ++ key)) = none := by decide +kernel
  refine ⟨by simp [ManifestReceipt.waitForPin,noToken],?_⟩
  rw [ManifestKey.selected,show ManifestKey.strip (" " ++ key) = ManifestKey.strip key
    by decide +kernel,← ManifestKey.selected]
  exact loaded

def result : ManifestReceipt.Output :=
  ⟨[],[],⟨none,none,[]⟩,⟨id,id,id⟩,true,0,true⟩

theorem proceeded : ManifestReceipt.waiting session events result = true := by
  rw [ManifestReceipt.wait_iff ready,(KeyContinuity.emitted ready.1).1]
  exact ⟨rfl,⟨key,by decide +kernel,by decide +kernel⟩,rfl,rfl⟩

theorem final_cleanup :
    PrivateCleanup.Removed session.user
      (ManifestCustody.stage session (events ++ ManifestCustody.closeout session
        (written (stage key)).length true)) := by
  exact (ManifestCustody.retired ready "soraswap-trader-api-publisher-key.fixture.d4.i7").2

end SoraSwap.ManifestCases
