/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallDisclosure

/-! The comparison uses only the public projection. Any substitution in an accepted executable is observable, including a change to argument presence. -/
namespace SoraSwap.CallControls

open AssetIntent (Ticket)
open AssetValues (Values)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)
open CallBinding (inspect make Certified)
open CallFrame (Call Fits executable parse)

variable {p : Profile} {chain : UInt16} {c c' : Context} {d : Delivery c} {e : Delivery c'}
  {t u : Ticket} {vs : Values} {image raw other : Bytes} {x y : Call}

theorem independent (address : t.address = u.address) (method : t.method = u.method)
    (abi : t.signature.params = u.signature.params) (args : t.args = u.args)
    (code : d.prep.stable.code.codeHash = e.prep.stable.code.codeHash) :
    inspect p chain d t image raw = inspect p chain e u image raw := by
  simp only [inspect,MixedBinding.expected,ArgumentOperands.canonical,make,address,method,abi,args,code]
  rfl

theorem altered (cert : Certified chain d t vs) (ok : inspect p chain d t image raw = true)
    (changed : other ≠ raw) : inspect p chain d t image other = false := by
  cases h : inspect p chain d t image other with
  | false => rfl
  | true => exact False.elim (changed (CallDisclosure.unique cert h ok).1)

theorem stale (cert : Certified chain d t vs)
    (bad : CallArtifact.literal image ≠ d.exchange.artifact) :
    inspect p chain d t image raw = false := by
  cases h : inspect p chain d t image raw with
  | false => rfl
  | true =>
    obtain ⟨_,ok⟩ := (CallBinding.exact cert).mp h
    exact False.elim (bad (ok.approved.trans cert.localCode.symm))

theorem invalid (cert : Certified chain d t vs) (bad : ¬ MixedRows.Allowed p chain vs) :
    inspect p chain d t image raw = false := by
  cases h : inspect p chain d t image raw with
  | false => rfl
  | true =>
    obtain ⟨args,ok⟩ := (CallBinding.exact cert).mp h
    have got := (CallBinding.argument_iff cert).mpr ok.arguments
    have yes : MixedBinding.inspect p chain t args = true := decide_eq_true got
    rw [cert.mixed.refused bad] at yes
    contradiction

theorem target (cert : Certified chain d t vs) (fits : Fits x)
    (changed : x.address ≠ t.address ∨ x.code ≠ CallArtifact.code image ∨ x.entrypoint ≠ t.method) :
    inspect p chain d t image (executable x) = false := by
  cases h : inspect p chain d t image (executable x) with
  | false => rfl
  | true =>
    obtain ⟨_,ok⟩ := (CallBinding.exact cert).mp h
    have eq := (CallFrame.unique ok.bytes.1 fits).mp ok.bytes.2
    subst x
    simp [make] at changed

theorem omitted (cert : Certified chain d t vs) (fits : Fits x) (no : x.arguments = none)
    (present : t.signature.params ≠ []) : inspect p chain d t image (executable x) = false := by
  cases h : inspect p chain d t image (executable x) with
  | false => rfl
  | true =>
    obtain ⟨args,ok⟩ := (CallBinding.exact cert).mp h
    have eq := (CallFrame.unique ok.bytes.1 fits).mp ok.bytes.2
    have nil : args = none := (congrArg Call.arguments eq).trans no
    subst args
    exact False.elim (present ok.arguments)

end SoraSwap.CallControls
