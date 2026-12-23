/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallBinding
import SoraSwap.MixedDisclosure

/-! The bare call exposes the target and code identity. At a fixed ABI, profile and account chain an accepted projected call reveals the canonical public argument bytes. -/
namespace SoraSwap.CallDisclosure

open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetBinding (Binding)
open AssetValues (Values)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open NoritoChecksum (Bytes)
open ArgumentObject (bytes)
open ArgumentOperands (Bound)
open IdSyntax (Profile)
open CallBinding (inspect make Certified Accepted)
open CallFrame (parse executable)

def payload (p : Profile) (chain : UInt16) (ps : List AssetABI.Param) (raw : Bytes) := do
  let x ← parse raw
  match x.arguments with
  | none => if ps.isEmpty then some (bytes []) else none
  | some r => MixedBinding.recover p chain ps r

variable {n m : Nat} {p : Profile} {chain : UInt16} {t u : Ticket} {vs ws : Values} {c c' : Context}
  {d : Delivery c} {e : Delivery c'} {a b : Binding} {op : Ledger.Op n} {step : Ledger.Op m}
  {ρ : Resolution n} {σ : Resolution m} {raw other image file : Bytes} {args more : Option Bytes}

theorem digest (cert : Certified chain d t vs) (ok : Accepted p chain d t vs image raw args) :
    ∃ out, PayloadHash.Conforms (CallArtifact.message image) out ∧
      ArgumentHash.hex (DetachedSigning.Projection.mark out) = d.exchange.code ∧
      CallArtifact.literal image = d.exchange.artifact := by
  have size := ok.size
  have valid : CallArtifact.Valid image := by
    have dom : CallArtifact.domain.length = 31 := by decide +kernel
    rw [CallArtifact.Valid,CallArtifact.message,List.length_append,dom]
    unfold CallBinding.maximum at size
    omega
  obtain ⟨out,hash,eq⟩ := CallArtifact.exact.mp ⟨valid,ok.approved⟩
  exact ⟨out,hash,eq.trans cert.browser.symm,ok.approved.trans cert.localCode.symm⟩

theorem read (cert : Certified chain d t vs) (ok : Accepted p chain d t vs image raw args) :
    (parse raw).map (fun x => (x.address,ArgumentHash.hex x.code,x.entrypoint,x.arguments)) =
      some (d.prep.stable.target.address,d.prep.stable.code.codeHash,
        d.prep.stable.target.entrypoint,args) := by
  rw [ok.read,Option.map_some]
  rw [← cert.address,← cert.method,← ok.approved]
  rfl

theorem recovered (one : Bound d ρ t vs a op) (ok : Accepted p chain d t vs image raw args) :
    payload p chain t.signature.params raw = some (bytes t.args) := by
  rw [payload,ok.read]
  cases args with
  | some r =>
    exact (show MixedBinding.Record p chain t vs r from ok.arguments).recovered
  | none =>
    have nil : t.signature.params = [] := ok.arguments
    have empty := (NumericCoverage.empty one.numbers).mpr nil
    have h := one.reconstructed
    rw [empty,nil] at h
    rw [nil]
    exact h

theorem unique (cert : Certified chain d t vs)
    (one : inspect p chain d t image raw = true) (two : inspect p chain d t file other = true) :
    raw = other ∧ CallArtifact.code image = CallArtifact.code file := by
  obtain ⟨x,r⟩ := (CallBinding.exact cert).mp one
  obtain ⟨y,s⟩ := (CallBinding.exact cert).mp two
  have pair := Option.some.inj (((CallBinding.argument_iff cert).mpr r.arguments).symm.trans
    ((CallBinding.argument_iff cert).mpr s.arguments))
  have code := CallArtifact.same.mp (r.approved.trans s.approved.symm)
  exact ⟨by rw [← r.bytes.2,← s.bytes.2,make,make,code,pair],code⟩

theorem exact (one : Bound d ρ t vs a op) (r : Accepted p chain d t vs image raw args)
    (two : Bound e σ u ws b step) (s : Accepted p chain e u ws file other more)
    (params : t.signature.params = u.signature.params) :
    raw = other ↔ t.address = u.address ∧ d.prep.stable.code.codeHash = e.prep.stable.code.codeHash ∧
      t.method = u.method ∧ t.args.Perm u.args := by
  have first := one.verified.inputs.check.good
  have second := two.verified.inputs.check.good
  constructor
  · rintro rfl
    have eq := Option.some.inj (r.read.symm.trans s.read)
    have h := recovered one r
    rw [params,recovered two s] at h
    refine ⟨congrArg CallFrame.Call.address eq,?_,congrArg CallFrame.Call.entrypoint eq,
      (ArgumentObject.canonical first second).mp (Option.some.inj h).symm⟩
    rw [← r.approved,← s.approved]
    exact CallArtifact.same.mpr (congrArg CallFrame.Call.code eq)
  · rintro ⟨address,code,method,perm⟩
    have identity := CallArtifact.same.mp (r.approved.trans (code.trans s.approved.symm))
    have arguments : args = more := by
      cases args with
      | none =>
        have nil : u.signature.params = [] := params ▸ (show t.signature.params = [] from r.arguments)
        cases more with
        | none => rfl
        | some a => exact False.elim ((show MixedBinding.Record p chain u ws a from
            s.arguments).encoded.present nil)
      | some a =>
        have rec₁ : MixedBinding.Record p chain t vs a := r.arguments
        cases more with
        | none => exact False.elim (rec₁.encoded.present (params.trans s.arguments))
        | some b =>
          exact congrArg some ((MixedDisclosure.exact one rec₁ two s.arguments params).mpr perm)
    rw [← r.bytes.2,← s.bytes.2,make,make,identity,method,address,arguments]

end SoraSwap.CallDisclosure
