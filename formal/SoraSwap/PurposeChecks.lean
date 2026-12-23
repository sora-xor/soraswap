/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposePrivacy
import SoraSwap.PurposeTickets
import SoraSwap.QuantityChecks

/-! Combine the public native subject, wallet and quantity vectors with
the corresponding ordinary contexts. The original synthetic D7 samples
have placeholder contexts and must fail ordinary authorization. -/
namespace SoraSwap.PurposeChecks
open StateRoot (Bytes)
open PurposeFrames (Instruction valid purpose)
open PurposeVectors (subject direct atomic independent mint burn data)
open PurposeGroup (check project expand)
open QuantityFact (Fact)
open QuantityVectors (keys row)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def sample (k : String) (x : Fact Bytes) : Fact Bytes :=
  {x with grant := {x.grant with context := data (k ++ ".digest")}}

def payment := sample "direct" (row "0" 0)
def repeated := sample "independent" (row "2" 0)
def issue := sample "mint" (row "3" 0)
def destroy := sample "burn" (row "3" 1)

theorem native {k : String} {x : Instruction} (ok : PurposeVectors.check k x = true) :
    valid x = true ∧ expand x = (PurposeEffect.parts x).map fun p =>
      (p,⟨QuantityAuthority.digest x.subject,data (k ++ ".digest")⟩) := by
  obtain ⟨yes,equal⟩ := Bool.and_eq_true_iff.mp ok
  have digest : (purpose x).val = data (k ++ ".digest") := (of_decide_eq_true equal).2
  exact ⟨yes,by simp only [expand,QuantityAuthority.grant,PurposeFrames.authorization,digest]⟩

theorem ordinary :
    check [direct,independent,mint,burn] [payment,repeated,issue,destroy] = true ∧
    check [direct] [row "0" 0] = false ∧
    check [mint,burn] [destroy,issue] = false ∧
    check [direct,independent] [payment] = false := by
  obtain ⟨d,dx⟩ := native PurposeVectors.directBytes
  obtain ⟨i,ix⟩ := native PurposeVectors.independentBytes
  obtain ⟨m,mx⟩ := native PurposeVectors.mintBytes
  obtain ⟨b,bx⟩ := native PurposeVectors.burnBytes
  simp only [check,List.all_cons,List.all_nil,d,i,m,b,PurposeGroup.cons,dx,ix,mx,bx]
  decide +kernel

theorem sizes :
    valid ⟨subject,.transfer .atomic []⟩ = false ∧
    valid ⟨subject,.transfer .direct [PurposeVectors.leg "direct.0",
      PurposeVectors.leg "direct.0"]⟩ = false ∧
    valid ⟨subject,.transfer .independent []⟩ = false := by decide +kernel

theorem principal :
    PurposeHost.exactMatch keys QuantityVectors.pay direct = true ∧
    PurposeHost.exactMatch keys QuantityVectors.selfPay independent = false ∧
    PurposeHost.exactMatch keys QuantityVectors.pay atomic = false ∧
    PurposeHost.exactMatch keys QuantityVectors.mint mint = true ∧
    PurposeHost.exactMatch keys QuantityVectors.burn burn = true ∧
    PurposeHost.exactMatch keys QuantityVectors.mint burn = false ∧
    PurposeHost.exactMatch keys QuantityVectors.selfPay direct = false := by decide +kernel

def rules (issuer : Bytes) : AssetEmission.Rules 2 :=
  ⟨keys,fun _ => none,fun _ => [],fun _ => issuer,keys.wallet,fun _ => none⟩

def replay (issuer : Bytes) :=
  PurposeIssuer.check (rules issuer) (fun _ _ => true) [mint]
    {(QuantityVectors.state 0 0) with policy := fun _ => .once} 0 [QuantityVectors.mint]

theorem closed : replay subject = true ∧ replay [] = false := by decide +kernel

end SoraSwap.PurposeChecks
