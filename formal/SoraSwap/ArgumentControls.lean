/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentOperands
import SoraSwap.ArgumentVectors
import SoraSwap.BrowserExample

/-! Acceptance and refusal at the argument and admission boundaries. -/
namespace SoraSwap.ArgumentControls

open ArgumentCheck (check Input)
open SignedExample (arguments argumentDigest)
open BrowserExample (delivery response expected stable)
open ArgumentHash (text)

def quote (raw : Option String) : Input :=
  ⟨raw,argumentDigest,argumentDigest,some argumentDigest⟩

def wrong := String.ofList (List.replicate 64 '0')

theorem funded : ArgumentDelivery.browser delivery = true := by
  change check (quote (some arguments)) && decide
    (SignedExample.artifactHash = BrowserExample.code.codeHash) = true
  decide +kernel

theorem replay :
    ArgumentVerifier.compare (DetachedSigning.Projection.digest SignedExample.context.blake)
      delivery.prep (ArgumentVerifier.observed delivery) = true := by
  obtain ⟨_,ok⟩ := ArgumentDelivery.approved.mp funded
  exact ArgumentVerifier.replay ok

theorem reordered : check ⟨some "{\"m\":\"😺\",\"z\":\"3\",\"a\":\"Ω\"}",
    text (ArgumentObject.bytes ArgumentVectors.mixed),text (ArgumentObject.bytes ArgumentVectors.mixed),
    none⟩ = true := by decide +kernel

theorem absent : check ⟨none,text [],text [],none⟩ = true := by decide +kernel

theorem changed : check (quote (some "{\"amount\":\"2\"}")) = false := by decide +kernel

theorem malformed :
    ArgumentObject.read (some "{\"amount\":1}") = none ∧
    ArgumentObject.read (some "{\"amount\":\"1\",\"amount\":\"1\"}") = none ∧
    ArgumentObject.read (some "{}") = none ∧
    ArgumentObject.read (some "{ \"amount\":\"1\"}") = none := by decide +kernel

theorem agreed_wrong : check ⟨some arguments,wrong,wrong,some wrong⟩ = false := by decide +kernel

theorem inconsistent :
    check { quote (some arguments) with stable := some wrong } = false ∧
    check { quote (some arguments) with argumentHex := wrong } = false ∧
    check { quote (some arguments) with localHex := wrong } = false := by decide +kernel

theorem changed_response {h : String} (diff : h ≠ argumentDigest) :
    BrowserSubmission.checks delivery expected
      { response with stable := { stable with payloadDigest := h } } = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact diff (congrArg CallBudget.Stable.payloadDigest ((BrowserSubmission.admitted ..).mp yes).2.1)

end SoraSwap.ArgumentControls
