/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10WriterFields
import SoraSwap.CodeC10WriterInventory

/-! Bind a full ABI selection to the ticket restored from the actual
posted batch. Screen the authenticated request metadata as well as
the argument table. A nonce or body can be empty. -/
namespace SoraSwap.CodeC10WriterPrivacy
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentOutput (clear Field representations)
open CodeC10IntervalOutput (signed Hidden hidden)
open CodeC10Intervals (starts)
open CodeC10WriterInventory (covers covers_iff)
open AssetIntent (Ticket)
open AssetSignatures (all)
open ResponseTokens (Codecs forms)
open ClientEcho (utf8)
open SigningFiles (Bytes)
open IdSyntax (Profile)
open MultiSigner (Directory)

def names := ["authority","contract_address","payload"]

def text (c : Codecs) (t : Ticket) :=
  (((names.filterMap t.fields).flatMap (forms c)).filter fun v => !v.isEmpty).map utf8

def frames (sha : SignerAudit.Hashes) (t : Ticket) :=
  [t.request.body,t.request.nonce,CanonicalRequest.signed (sha t.key) t.request]

def protect (sha : SignerAudit.Hashes) (c : Codecs) (t : Ticket) :=
  (frames sha t).filter (fun b => !b.isEmpty) ++ text c t

def screen (sha : SignerAudit.Hashes) (c : Codecs) (t : Ticket)
    (keys : List String) (raw : Bytes) :=
  covers t.signature keys && starts (clear (protect sha c t)) raw

variable {n : Nat}
def check (r : Run n Word) (c : Codecs) (keys : List String) (raw : Bytes) :=
  (signed r).any fun (t,_) => screen r.p.sha c t keys raw

variable {r : Run n Word} {t : Ticket} {j : Invocation} {p : Profile} {d : UInt16}
  {raw : Bytes} {c : Codecs} {keys : List String} {sha : SignerAudit.Hashes}
  {users : Directory} {network : Bytes}

structure Metadata (sha : SignerAudit.Hashes) (users : Directory)
    (c : Codecs) (t : Ticket) (raw : Bytes) : Prop where
  binary : ∀ bs ∈ frames sha t, bs ≠ [] → Hidden [bs] raw
  strings : ∀ name ∈ names, ∀ value, t.fields name = some value →
    ∀ form ∈ forms c value, form ≠ "" → Hidden [utf8 form] raw
  authority : (users t.key).account ≠ "" → Hidden [utf8 (users t.key).account] raw
  address : t.address ≠ "" → Hidden [utf8 t.address] raw

theorem metadata (valid : AssetIntent.Valid network users all t)
    (ok : screen sha c t keys raw = true) : Metadata sha users c t raw := by
  have safe := hidden.mp (Bool.and_eq_true_iff.mp ok).2
  have words : ∀ name ∈ names, ∀ value, t.fields name = some value →
      ∀ form ∈ forms c value, form ≠ "" → Hidden [utf8 form] raw := by
    intro name member value get form chosen ne
    exact CodeC10IntervalOutput.subset safe fun w mem => by
      cases List.mem_singleton.mp mem
      exact List.mem_append_right _ (List.mem_map.mpr ⟨form,List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨value,List.mem_filterMap.mpr ⟨name,member,get⟩,chosen⟩,
          by simp [ne]⟩,rfl⟩)
  refine ⟨?_,words,words _ (by simp [names]) _ valid.authority _ List.mem_cons_self,
    words _ (by simp [names]) _ valid.address _ List.mem_cons_self⟩
  intro bs mem ne
  exact CodeC10IntervalOutput.subset safe fun w hit => by
    cases List.mem_singleton.mp hit
    exact List.mem_append_left _ (List.mem_filter.mpr ⟨mem,by simp [ne]⟩)

def Selected (p : Profile) (d : UInt16) (c : Codecs) (j : Invocation) (r : Run n Word)
    (t : Ticket) (keys : List String) (raw : Bytes) :=
  ∃ vs, CodeC10ArgumentOutput.read p d j r = some (t,vs) ∧
    AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ key ∈ keys, ∃ v wire, Field p d j t vs key v wire ∧ Hidden (representations c v wire) raw

structure Safe (p : Profile) (d : UInt16) (c : Codecs) (j : Invocation) (r : Run n Word)
    (t : Ticket) (raw : Bytes) : Prop where
  ticket : AssetIntent.Valid r.d.network r.d.users all t
  resolved : CodeC10WriterInventory.resolve t.root = some t.signature
  arguments : CodeC10WriterFields.Full p d c j t raw
  request : Metadata r.p.sha r.d.users c t raw

theorem safe {entries : List AssetAccess.Entry}
    (valid : AssetIntent.Valid r.d.network r.d.users all t)
    (cert : AssetABI.Complete entries all)
    (selection : Selected p d c j r t keys raw)
    (ok : check r c keys raw = true) : Safe p d c j r t raw := by
  obtain ⟨vs,read,typed,allKeys⟩ := selection
  rw [check,CodeC10IntervalOutput.restored read typed,Option.any_some] at ok
  have every := covers_iff.mp (Bool.and_eq_true_iff.mp ok).1
  exact ⟨valid,CodeC10WriterInventory.resolve_iff.mpr ⟨valid.declared,valid.name⟩,
    CodeC10WriterFields.full (r := r) valid cert
      ⟨vs,read,typed,fun k mem => allKeys k (every k mem)⟩,metadata valid ok⟩

end SoraSwap.CodeC10WriterPrivacy
