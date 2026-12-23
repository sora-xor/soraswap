/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubPrivacy
import SoraSwap.AssetPermitExamples
import SoraSwap.CodeC10PrincipalChecks

/-! Public synthetic request bodies, identity codecs and an I105
recipient. The examples check response filtering separately from
transaction signing and ledger admission. -/
namespace SoraSwap.CodeC10HubPrivacyChecks
open N3xIntent (Route)
open CodeC10HubPrivacy (screen blockedWire blockedText)
open IdentifierSamples (profile)
open CodeC10PrincipalChecks (user)
open ClientEcho (utf8)
open AssetIntent (Ticket)
open AssetPermitExamples (approve)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 512
set_option Elab.async false

def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩

def deposit : Ticket :=
  (approve "n3x.n3x_hub" "deposit_and_mint" Route.deposit.signature.params
    [("kusd_in","0"),("usdt_in","21"),("usdc_in","34")] []).ticket

def burn : Ticket :=
  (approve "n3x.n3x_hub" "burn_and_redeem" Route.burn.signature.params
    [("n3x_amount","7")] []).ticket

def claim (recipient : String) : Ticket :=
  (approve "n3x.n3x_hub" "claim_fees" Route.claim.signature.params
    [("recipient",recipient)] []).ticket

def recipient := Identifier.text 369 (user 18)

theorem quantities :
    screen profile 369 codecs deposit (utf8 "ok") = true ∧
    screen profile 369 codecs burn (utf8 "ok") = true := by
  decide +kernel

theorem account : screen profile 369 codecs (claim recipient) (utf8 "ok") = true := by
  decide +kernel

theorem depositFields :
    screen profile 369 codecs deposit (utf8 "a2" ++ utf8 "1b") = false ∧
    screen profile 369 codecs deposit (utf8 "34") = false ∧
    screen profile 369 codecs deposit (utf8 "0") = false := by
  decide +kernel

-- Starting at the second slash reveals the signed burn amount.
def nested := utf8 "\\\\u0037!"

theorem escaped :
    OutputEscapes.decode nested = utf8 "\\u0037!" ∧
    OutputEscapes.decode ((nested.drop 1).take 6) = utf8 "7" ∧
    screen profile 369 codecs burn nested = false := by
  decide +kernel

theorem malformed :
    screen profile 369 codecs (claim "invalid") [] = false ∧
    screen profile 369 codecs {burn with signature := Route.claim.signature} [] = false ∧
    screen profile 369 codecs {deposit with args := deposit.args.tail} [] = false ∧
    screen profile 369 codecs {deposit with args := burn.args ++ deposit.args} [] = false := by
  decide +kernel

theorem recipientText :
    screen profile 369 codecs (claim recipient) (utf8 recipient) = false := by
  exact blockedText (key := "recipient") (value := recipient) (form := recipient)
    (bs := utf8 recipient) (part := utf8 recipient)
    (by simp [claim,approve]) (by decide +kernel) (.inl rfl) (by simp) .literal
    (by simp) (by simp)

theorem recipientWire :
    screen profile 369 codecs (claim recipient) (IdentifierFrame.envelope (user 18)) = false := by
  have stored : MixedAtom.encode profile 369 (NumericRecord.atom (.account recipient)) =
      some (IdentifierFrame.envelope (user 18)) := by
    decide +kernel
  exact blockedWire (vs := [("recipient",.account recipient)]) (key := "recipient")
    (bs := IdentifierFrame.envelope (user 18)) (part := IdentifierFrame.envelope (user 18))
    (v := .account recipient) rfl rfl stored (by simp) .literal (by simp) (by simp)

end SoraSwap.CodeC10HubPrivacyChecks
