/- SPDX-License-Identifier: Apache-2.0 -/
import C10PrincipalExamples
import C10ArgumentExamples
import SoraSwap.EdSentExample

/-! Canonical V1 cover call on a synthetic network. The compiled image
is selected by the existing C10 certificate. Only the test controller,
an example contract address and a synthetic gas quote are used. -/
namespace CoverPayment
open SoraSwap
open SignedExample (pk blake network)
open NoritoChecksum (Bytes little read)
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000

def chain : UInt16 := 369
def account := Authority.Projection.authority chain pk
def address := "irohac1qyqqqqqqqqqqqqr9f5mkskjdpmf9w8en4ct605jjwn9mjjglmqwvd"
def contract := "cover.policy_manager"
def method := "fund_reserve"
def fields : AssetPayload.Fields := [("amount","0.25")]
def args := ArgumentObject.render fields
def commitment := ArgumentHash.text (ArgumentObject.bytes fields)
def record := EntryRecord.record (EntrySchema.hash GuestArguments.params)
  [CodeC10PrincipalChecks.amount]

def image := little raw11.size raw11.raw
def code : Bytes := little 32 0x859da97a9c74dc17962e0a725565ebfc7ac503865763d90d8df7d0432e1326ae

theorem artifact : CallArtifact.code image = code := by
  have eq := (CodeDigest.exact raw11).symm.trans digest11
  have recover (xs : Bytes) (n : xs.length = 32) : little 32 (read xs) = xs := by
    have h := (SeedHash.exact_bytes xs.reverse).2
    rw [List.length_reverse,n] at h
    rw [little,NoritoChecksum.read,h,List.reverse_reverse]
  exact (recover _ (CallArtifact.size image)).symm.trans (congrArg (little 32) eq)

def call : CallFrame.Call := ⟨address, code, method, some record⟩
def fee := PayloadFee.frame 1875000 []
def parts : CallPayload.Parts :=
  ⟨network.bytes,AccountHeader.identifier pk.val,100,CallFrame.executable call,
   CallBudget.window,fee,PayloadMetadata.build call fields⟩
def payload := CallPayload.bare parts
def transaction := DetachedSigning.Projection.digest blake payload

theorem limits : CallFrame.Fits call ∧ CallPayload.Fits parts ∧ 0 < payload.length := by
  decide +kernel

theorem exposed : CodeC10ArgumentBrowser.unpack payload = some call := by
  simp only [CodeC10ArgumentBrowser.unpack,payload,CallPayload.exact.mpr ⟨limits.2.1,rfl⟩,
    Option.bind_eq_bind,Option.bind_some]
  exact CallFrame.exact.mpr ⟨limits.1,rfl⟩

def inner : Bytes := [
  112,88,245,33,68,72,11,185,43,70,202,98,
  236,229,142,135,119,99,195,222,6,192,88,40,
  8,9,154,154,101,13,98,230,147,81,79,218,
  30,217,199,135,72,93,14,94,9,184,113,228,
  254,77,19,210,142,219,162,110,234,221,233,191,
  110,17,53,13]

theorem innerValid : EdDelivery.Evidence pk transaction (SignatureEncoding.encode inner) := by
  apply EdSentExample.evidence
  decide +kernel

theorem payloadLength : payload.length = 720 := by decide +kernel
theorem accountReady : account ≠ "" := by decide +kernel

end CoverPayment
