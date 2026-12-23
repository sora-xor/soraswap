/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallFrame
import SoraSwap.MixedBinding
import SoraSwap.PrivateRecord

/-! Compare the literal target, local artifact and optional arguments of a projected bare executable against the same authorized call. -/
namespace SoraSwap.CallBinding

open IdSyntax (Profile)
open BrowserSubmission (Delivery)
open SignedCalls (Context)
open AssetIntent (Ticket)
open AssetValues (Values)
open NoritoChecksum (Bytes)
open CallFrame (Call Fits executable parse)
open CallArtifact (code literal)
open ClientEcho (utf8)

def maximum := 16 * 1024 * 1024

def make (t : Ticket) (image : Bytes) (args : Option Bytes) : Call :=
  ⟨t.address,code image,t.method,args⟩

variable {c : Context}

def inspect (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (image raw : Bytes) :=
  decide (image.length ≤ maximum) &&
    decide (literal image = d.prep.stable.code.codeHash) &&
    (MixedBinding.expected p chain t).any fun args =>
      let x := make t image args
      decide (Fits x ∧ executable x = raw)

def Argument (p : Profile) (chain : UInt16) (t : Ticket) (vs : Values) : Option Bytes → Prop
  | none => t.signature.params = []
  | some r => MixedBinding.Record p chain t vs r

structure Certified (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values) : Prop where
  mixed : MixedBinding.Certified chain d t vs
  address : t.address = d.prep.stable.target.address
  method : t.method = d.prep.stable.target.entrypoint
  length : (utf8 t.method).length ≤ 80
  browser : d.exchange.code = d.prep.stable.code.codeHash
  localCode : d.exchange.artifact = d.prep.stable.code.codeHash

structure Accepted (p : Profile) (chain : UInt16) (d : Delivery c) (t : Ticket) (vs : Values)
    (image raw : Bytes) (args : Option Bytes) : Prop where
  size : image.length ≤ maximum
  approved : literal image = d.prep.stable.code.codeHash
  arguments : Argument p chain t vs args
  read : parse raw = some (make t image args)

variable {chain : UInt16} {p : Profile} {d : Delivery c} {t : Ticket} {vs : Values}
  {image raw : Bytes} {args : Option Bytes}

theorem live : ∀ s ∈ AssetSignatures.all, (utf8 s.root).length ≤ 80 := by
  have h : AssetSignatures.all.all (fun s => decide ((utf8 s.root).length ≤ 80)) = true :=
    by decide +kernel
  simpa only [List.all_eq_true,decide_eq_true_eq] using h

theorem establish {network users} (ticket : AssetIntent.Valid network users AssetSignatures.all t)
    (approved : ArgumentDelivery.Approved d t.args) (mixed : MixedBinding.Certified chain d t vs)
    (address : t.address = d.prep.stable.target.address)
    (method : t.method = d.prep.stable.target.entrypoint) : Certified chain d t vs := by
  have h := live _ ticket.declared
  rw [ticket.name,AssetIntent.Ticket.root] at h
  have append (s u : String) : utf8 (s ++ u) = utf8 s ++ utf8 u := PrivateRecord.utf8_append s u
  rw [append,List.length_append] at h
  exact ⟨mixed,address,method,by omega,approved.code,approved.artifact⟩

theorem argument_iff (cert : Certified chain d t vs) :
    MixedBinding.expected p chain t = some args ↔ Argument p chain t vs args := by
  have test : MixedBinding.expected p chain t = some args ↔
      MixedBinding.inspect p chain t args = true := by simp [MixedBinding.inspect]
  rw [test]
  cases args with
  | none => exact cert.mixed.missing _
  | some r => exact cert.mixed.compare _ r

theorem bounded (ok : Argument p chain t vs args) : CallFrame.Bounded args := by
  cases args with
  | none => decide
  | some r => exact (show MixedBinding.Record p chain t vs r from ok).encoded.bounded

theorem exact (cert : Certified chain d t vs) : inspect p chain d t image raw = true ↔
    ∃ a, Accepted p chain d t vs image raw a := by
  simp only [inspect,Bool.and_eq_true,decide_eq_true_eq,Option.any_eq_true]
  constructor
  · rintro ⟨⟨size,approved⟩,a,got,valid⟩
    exact ⟨a,size,approved,(argument_iff cert).mp got,CallFrame.exact.mpr valid⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨h.size,h.approved⟩,a,(argument_iff cert).mpr h.arguments,CallFrame.exact.mp h.read⟩

theorem Accepted.bytes (ok : Accepted p chain d t vs image raw args) :
    Fits (make t image args) ∧ executable (make t image args) = raw :=
  CallFrame.exact.mp ok.read

theorem complete (cert : Certified chain d t vs) (address : (utf8 t.address).length = 60) :
    (∃ bs, inspect p chain d t image bs = true) ↔
    image.length ≤ maximum ∧ literal image = d.prep.stable.code.codeHash ∧
      MixedRows.Allowed p chain vs := by
  constructor
  · rintro ⟨bs,yes⟩
    obtain ⟨a,ok⟩ := (exact cert).mp yes
    have got := (argument_iff cert).mpr ok.arguments
    exact ⟨ok.size,ok.approved,(cert.mixed.complete p).mp ⟨a,decide_eq_true got⟩⟩
  · rintro ⟨size,approved,allowed⟩
    obtain ⟨a,got⟩ := (cert.mixed.complete p).mpr allowed
    have ok : Argument p chain t vs a := (argument_iff cert).mp (of_decide_eq_true got)
    have enough : Fits (make t image a) := by
      apply CallFrame.room (CallArtifact.size image) (bounded ok)
      change (utf8 t.address).length + (utf8 t.method).length ≤ _
      have h := cert.length
      omega
    exact ⟨_,(exact cert).mpr ⟨a,size,approved,ok,CallFrame.exact.mpr ⟨enough,rfl⟩⟩⟩

end SoraSwap.CallBinding
