/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Address
import NativeC10Lifecycle
import NativeC10Manifest
import NativeC10Gate

/-!
Replace the abstract contract binding and manifest oracles with one
projection of captured registration, address and lifecycle records.
This is the stricter post-genesis, height-aware receipt policy.
-/
namespace SoraSwap.NativeC10Registry
open Iroha (AccountId)
open SigningFiles (Bytes)
open CodeC10Policy (Loaded)
open CodeC10Selectors (Table Row)
open NativeOwnerRules (Encoding)
open NativeC10Address (Deployment derive dataspace subject)
open NativeC10Identity (Binding World Snapshot Live)
open NativeC10Lifecycle (Record Marker Active binding)
open NativeC10Manifest (Key Trust Manifest Located)
open NativeC10Live (Observe)
open NativeProgram (Store)

inductive Scope where
  | global
  | privateSpace (space : UInt64)
  deriving DecidableEq

/-- The immutable routing root, deployment witnesses and publication
policy are fixed for the receipt. An unresolved root cannot dispatch. -/
structure Context where
  network : Bytes
  height : UInt64
  root : Option Scope
  deployment : String → Option Deployment
  publication : Trust

structure State where
  transaction : Option UInt64
  currentSpace : Option UInt64
  records : String → Option Record
  active : String → Option Nat
  markers : String → Marker
  reverse : String → Option NativeC10Identity.Alias
  aliases : List (String × String)
  present : AccountId → Bool
  grants : NativeC10Grants.Grants
  catalog : NativeC10Manifest.Catalog

abbrev Capture := Nat → Store → State

def inScope (ctx : Context) (s : State) (space : UInt64) : Bool :=
  match ctx.root with
  | some .global => true
  | some (.privateSpace d) => decide (space = d ∧ s.transaction = some d ∧ s.currentSpace = some d)
  | none => false

def address (ctx : Context) (s : State) (name : String) : Option UInt64 := do
  let d ← ctx.deployment name
  guard (ctx.network.length = 32 ∧ d.network = ctx.network ∧
    I105.Projection.valid d.deployer = true ∧ inScope ctx s d.space = true ∧ derive d = name)
  return d.space

def instanceAt (ctx : Context) (enc : Encoding) (s : State) (name : String) :
    Option Binding := do
  let r ← s.records name
  guard (NativeC10Lifecycle.check ctx.height (subject enc name) s.present (s.active name) r = true)
  return binding r

def artifact (files : List Loaded) (codes : List Nat) (ctx : Context) (s : State)
    (name : String) (code : Nat) : Option String := do
  let space ← address ctx s name
  NativeC10Manifest.lookup ctx.publication files codes s.catalog ⟨space,code⟩

def world (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding) (s : State) :
    World := ⟨instanceAt ctx enc s,s.active,artifact files codes ctx s,s.reverse,
      s.aliases,s.present,s.grants⟩

def observe (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (states : Capture) : Observe := fun j store => world files codes ctx enc (states j store)

variable {files : List Loaded} {codes : List Nat} {ctx : Context} {enc : Encoding}
  {s : State} {name : String} {space : UInt64} {code : Nat} {owner : String}
  {actor : AccountId} {x : Snapshot} {nested : Bool} {catalog : List Row}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}

structure Address (ctx : Context) (s : State) (name : String) (space : UInt64) : Prop where
  network : ctx.network.length = 32
  source : ∃ d, ctx.deployment name = some d ∧ d.network = ctx.network ∧
    I105.Projection.valid d.deployer = true ∧ derive d = name ∧ d.space = space
  decoded : dataspace name = some space.toNat
  root : ctx.root = some .global ∨
    (ctx.root = some (.privateSpace space) ∧ s.transaction = some space ∧ s.currentSpace = some space)

theorem resolved (hit : address ctx s name = some space) : Address ctx s name space := by
  simp only [address,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at hit
  obtain ⟨d,dep,found⟩ := hit
  split at found
  case isFalse => simp at found
  rename_i ok
  obtain ⟨len,net,id,allows,derived⟩ := ok
  obtain ⟨_,_,eq⟩ := found
  have actual := Option.some.inj eq
  subst space
  refine ⟨len,⟨d,dep,net,id,derived,rfl⟩,by rw [← derived]; exact (NativeC10Address.address d).2,?_⟩
  cases e : ctx.root with
  | none => simp [inScope,e] at allows
  | some r =>
    cases r with
    | global => exact .inl rfl
    | privateSpace k =>
      simp only [inScope,e,decide_eq_true_eq] at allows
      obtain ⟨rfl,a,b⟩ := allows
      exact .inr ⟨rfl,a,b⟩

theorem isolated {k : UInt64} (claim : Address ctx s name space) (root : ctx.root = some (.privateSpace k)) :
    space = k ∧ s.transaction = some k ∧ s.currentSpace = some k := by
  have scope := claim.root
  simp [root] at scope
  obtain ⟨rfl,a,b⟩ := scope
  exact ⟨rfl,a,b⟩

theorem record {b : Binding} (hit : instanceAt ctx enc s name = some b) :
    ∃ r, s.records name = some r ∧
      Active ctx.height (subject enc name) s.present (s.active name) r ∧ binding r = b := by
  simp only [instanceAt,Option.bind_eq_bind,Option.bind_eq_some_iff,guard,Option.pure_def] at hit
  obtain ⟨r,mem,seen⟩ := hit
  split at seen
  case isFalse => simp at seen
  rename_i valid
  exact ⟨r,mem,NativeC10Lifecycle.checked.mp valid,Option.some.inj seen.choose_spec.2⟩

theorem registered (ok : CodeC10Registry.Verified files codes)
    (hit : artifact files codes ctx s name code = some owner) :
    ∃ d f t m, Address ctx s name d ∧
      Located ctx.publication files s.catalog ⟨d,code⟩ f t m ∧ f.file.owner = owner := by
  obtain ⟨d,addr,found⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨f,t,m,here,key⟩ := (NativeC10Manifest.located ok).mp found
  exact ⟨d,f,t,m,resolved addr,here,key⟩

structure Attested (files : List Loaded) (ctx : Context) (enc : Encoding) (s : State)
    (x : Snapshot) (nested : Bool) (actor : AccountId) : Prop where
  authority : actor = subject enc x.address
  distinct : ∀ pk, actor ≠ NativeOwnerRules.owner enc pk
  current : s.active x.address = some x.code
  intact : ∃ r, s.records x.address = some r ∧
    Active ctx.height (subject enc x.address) s.present (s.active x.address) r ∧
    r.control.revision.toNat = x.revision ∧ r.control.active = some x.code ∧
    r.control.retained = some x.code
  selected : ∃ space f t m row, Address ctx s x.address space ∧
    Located ctx.publication files s.catalog ⟨space,x.code⟩ f t m ∧ row ∈ t.rows ∧
    row.contract = f.file.owner ∧ row.selector = x.entry ∧ row.authorization = x.auth ∧
    NativeC10Identity.callable nested row = true ∧
    (∃ entries, m.body.fields.entries = some entries ∧ NativeC10Manifest.descriptor row ∈ entries) ∧
    ∀ n, x.auth = .permission n →
      (n,NativeC10Manifest.PermissionScope.instanceOnly) ∈ m.body.fields.permissions ∧
      NativeC10Grants.Granted s.grants x.caller (.instanceGrant x.address n)

theorem attested (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle catalog)
    (live : Live catalog (world files codes ctx enc s) nested x actor) :
    Attested files ctx enc s x nested actor := by
  obtain ⟨r,found,control,bound⟩ :=
    record (ctx := ctx) (enc := enc) (s := s) (name := x.address) live.binding
  have fields := Binding.mk.inj bound
  have who : actor = subject enc x.address := fields.1.symm.trans control.identity
  refine ⟨who,fun pk => by rw [who]; exact NativeC10Address.separate _ _ pk,
    live.current,⟨r,found,control,fields.2⟩,?_⟩
  obtain ⟨owner,row,seen,select,auth,kind⟩ := live.selector
  obtain ⟨d,f,t,m,addr,loc,file⟩ :=
    registered (ctx := ctx) (s := s) (name := x.address) (code := x.code) ok seen
  obtain ⟨contract,entry,g,mem,_,_,_,_,link⟩ := selectors.forLookup select
  have same := CodeC10Selectors.unique (name := fun z => z.file.owner)
    coverage.names mem loc.localFile (link.contract.symm.trans (contract.trans file.symm))
  subst g
  obtain ⟨t',aligned,member⟩ := link.interface
  have eq := Option.some.inj (aligned.decoded.symm.trans (CodeC10Selectors.aligned loc.table).decoded)
  subst t'
  have signedRow := loc.entry member
  exact ⟨d,f,t,m,row,addr,loc,member,link.contract,entry,auth,kind,signedRow.1,
    fun n h => ⟨signedRow.2 n (auth.trans h),live.named h⟩⟩

theorem Attested.exclusive {y : Snapshot} {other : Bool} {v : State} {id : AccountId}
    (first : Attested files ctx enc s x nested actor)
    (next : Attested files ctx enc v y other id)
    (same : x.address = y.address) : actor = id := by
  rw [first.authority,next.authority,same]

theorem Attested.identity (proof : Attested files ctx enc s x nested actor) :
    ∃ d m b, dataspace x.address = some d.toNat ∧
      s.catalog.registered ⟨d,x.code⟩ = some m ∧
      NativeC10Manifest.Signed ctx.publication ⟨d,x.code⟩ m ∧
      s.catalog.stored ⟨d,x.code⟩ = some b ∧
      x.code = NoritoChecksum.read (CallArtifact.code b.bytes) := by
  obtain ⟨d,_,_,m,_,addr,located,_⟩ := proof.selected
  obtain ⟨b,stored,_,hash,_⟩ := located.bytes
  exact ⟨d,m,b,addr.decoded,located.catalog,located.signer,stored,hash⟩

end SoraSwap.NativeC10Registry
