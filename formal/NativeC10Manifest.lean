/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Identity
import SoraSwap.CodeC10Registry

/-!
Project a C10 registration onto the fields checked against the artifact.
The authorization envelope binds the complete canonical signing frame,
including fields outside this projection. Codec, signature verification,
signer binding and the historical publisher controller are external inputs.
-/
namespace SoraSwap.NativeC10Manifest
open Iroha (AccountId)
open SigningFiles (Bytes)
open CodeC10Selectors (Kind Authorization Table Row project)
open CodeC10Policy (Loaded)
open CodeC10Registry (Image image digest resolve Verified)

structure Key where
  space : UInt64
  code : Nat
  deriving DecidableEq

inductive PermissionScope where
  | instanceOnly
  | other (encoded : Bytes)
  deriving DecidableEq

structure Descriptor where
  name : String
  kind : Kind
  auth : Authorization
  deriving DecidableEq

def descriptor (row : Row) : Descriptor := ⟨row.selector,row.kind,row.authorization⟩

/-- Offsets and the source module name belong to the checked image.
The registration projection uses just the signed descriptor fields. -/
structure Fields where
  name : String
  code : Option Nat
  abi : Option Nat
  features : Option Nat
  permissions : List (String × PermissionScope)
  entries : Option (List Descriptor)
  deriving DecidableEq

def expected (k : Key) (t : Table) : Fields :=
  ⟨t.seiyaku,some k.code,some CodeC10Header.abi,some 0,
    t.permissions.map (fun n => (n,.instanceOnly)),some (t.rows.map descriptor)⟩

structure Body where
  fields : Fields
  /-- Exact captured content, including schemas, events, errors and state.
  The trusted codec must reject disagreement with the projection. -/
  complete : Bytes
  deriving DecidableEq

structure Attestation where
  key : Bytes
  signature : Bytes
  deriving DecidableEq

structure Manifest where
  body : Body
  provenance : Option Attestation
  deriving DecidableEq

inductive Controller where
  | single
  | multisig (members : List Bytes)
  | protocol
  deriving DecidableEq

structure Trust where
  c10Profile : Bytes
  publisher : Key → Option AccountId
  controller : Key → AccountId → Option Controller
  binds : AccountId → Bytes → Bool
  encode : Body → Option Bytes
  verify : Bytes → Bytes → Bytes → Bool

def authorized (p : Trust) (k : Key) (account : AccountId) (key : Bytes) :=
  match p.controller k account with
  | some .single => p.binds account key
  | some (.multisig members) => decide (key ∈ members)
  | _ => false

def verify (p : Trust) (k : Key) (m : Manifest) :=
  (p.publisher k).any fun a => m.provenance.any fun sig =>
    authorized p k a sig.key && (p.encode m.body).any fun frame =>
      p.verify sig.key frame sig.signature

structure Signed (p : Trust) (k : Key) (m : Manifest) : Prop where
  evidence : ∃ a sig frame, p.publisher k = some a ∧ m.provenance = some sig ∧
    p.encode m.body = some frame ∧ p.verify sig.key frame sig.signature = true ∧
    ((p.controller k a = some .single ∧ p.binds a sig.key = true) ∨
      ∃ members, p.controller k a = some (.multisig members) ∧ sig.key ∈ members)

variable {p : Trust} {k : Key} {m : Manifest}

theorem signed : verify p k m = true ↔ Signed p k m := by
  have policy (a : AccountId) (key : Bytes) :
      authorized p k a key = true ↔
        ((p.controller k a = some .single ∧ p.binds a key = true) ∨
          ∃ members, p.controller k a = some (.multisig members) ∧ key ∈ members) := by
    cases eq : p.controller k a with
    | none => simp [authorized,eq]
    | some c => cases c <;> simp [authorized,eq]
  simp only [verify,Option.any_eq_true,Bool.and_eq_true,policy]
  constructor
  · rintro ⟨a,pub,sig,used,allowed,msg,ok,checked⟩
    exact ⟨a,sig,msg,pub,used,ok,checked,allowed⟩
  · rintro ⟨a,sig,msg,pub,used,ok,checked,allowed⟩
    exact ⟨a,pub,sig,used,allowed,msg,ok,checked⟩

theorem noProtocol {a : AccountId} (pub : p.publisher k = some a) (ctrl : p.controller k a = some .protocol) :
    verify p k m = false := by
  cases eq : m.provenance <;> simp [verify,pub,eq,authorized,ctrl]

structure Catalog where
  baseline : Key → Bool
  profile : Key → Option Bytes
  registered : Key → Option Manifest
  stored : Key → Option Image

def lookup (p : Trust) (files : List Loaded) (codes : List Nat) (c : Catalog) (k : Key) :
    Option String := do
  guard (c.baseline k = false ∧ c.profile k = some p.c10Profile)
  let m ← c.registered k
  guard (verify p k m = true)
  let bytes ← c.stored k
  let f ← resolve files codes k.code
  let t ← project f
  guard (m.body.fields = expected k t ∧ image f = bytes)
  return f.file.owner

structure Located (p : Trust) (files : List Loaded) (c : Catalog) (k : Key)
    (f : Loaded) (t : Table) (m : Manifest) : Prop where
  unambiguous : c.baseline k = false
  profile : c.profile k = some p.c10Profile
  catalog : c.registered k = some m
  signer : Signed p k m
  stored : c.stored k = some (image f)
  localFile : f ∈ files
  key : digest f = k.code
  table : project f = some t
  fields : m.body.fields = expected k t

variable {files : List Loaded} {codes : List Nat} {c : Catalog} {owner : String}

theorem located (ok : Verified files codes) :
    lookup p files codes c k = some owner ↔
      ∃ f t m, Located p files c k f t m ∧ f.file.owner = owner := by
  simp only [lookup,Option.bind_eq_bind,Option.bind_eq_some_iff,CodeC10Registry.select ok,
    guard,Option.pure_def]
  constructor
  · intro h
    split at h
    case isFalse => simp at h
    rename_i profile
    obtain ⟨_,_,m,mem,rest⟩ := h
    split at rest
    case isFalse => simp at rest
    rename_i verified
    obtain ⟨_,_,bytes,stored,f,⟨inside,code⟩,t,selected,last⟩ := rest
    split at last
    case isFalse => simp at last
    rename_i matchFile
    obtain ⟨_,_,eq⟩ := last
    exact ⟨f,t,m,⟨profile.1,profile.2,mem,signed.mp verified,
      stored.trans (congrArg some matchFile.2.symm),inside,code,selected,matchFile.1⟩,
      Option.some.inj eq⟩
  · rintro ⟨f,t,m,h,rfl⟩
    simp [h.unambiguous,h.profile,h.catalog,signed.mpr h.signer,h.stored]
    exact ⟨f,⟨h.localFile,h.key⟩,t,h.table,⟨h.fields,rfl⟩,rfl⟩

variable {f g : Loaded} {t : Table}

theorem Located.bytes (x : Located p files c k f t m) :
    ∃ b, c.stored k = some b ∧ b = image f ∧
      k.code = NoritoChecksum.read (CallArtifact.code b.bytes) ∧ CodeC10Selectors.Aligned f t :=
  ⟨image f,x.stored,rfl,x.key.symm.trans (CodeDigest.exact f.file),
    CodeC10Selectors.aligned x.table⟩

theorem Located.unique (x : Located p files c k f t m) (ok : Verified files codes)
    (mem : g ∈ files) (same : digest g = k.code) : g = f :=
  CodeC10Registry.unique ok mem x.localFile (same.trans x.key.symm)

theorem Located.entry (x : Located p files c k f t m) {row : Row} (inside : row ∈ t.rows) :
    (∃ entries, m.body.fields.entries = some entries ∧ descriptor row ∈ entries) ∧
    (∀ n, row.authorization = .permission n →
      (n,PermissionScope.instanceOnly) ∈ m.body.fields.permissions) := by
  rw [x.fields]
  refine ⟨⟨_,rfl,List.mem_map_of_mem inside⟩,?_⟩
  intro n auth
  have declared := (CodeC10Selectors.aligned x.table).declarations row inside
  have member : n ∈ t.permissions := by
    cases kind : row.kind <;> simp [CodeC10Selectors.declared,kind,auth] at declared <;>
      exact declared
  exact List.mem_map_of_mem (f := fun name => (name,PermissionScope.instanceOnly)) member

end SoraSwap.NativeC10Manifest
