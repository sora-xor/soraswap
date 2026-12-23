/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Projection

/-!
Eliminate the free manifest encoder from a registered receipt. Complete
means the captured canonical C10 signing frame, before provenance. Verify
both its typed projection and every byte of the image-derived payload.
Only public data flow is modeled. Identity and signature verification
remain calls to the configured Iroha verifier.
-/
namespace SoraSwap.NativeC10Publisher
open SigningFiles (Bytes)
open CodeC10Policy (Loaded)
open CodeC10Registry (Verified resolve digest)
open NativeC10Envelope (Slots parse Canonical frame)
open NativeC10Descriptors (projection Projected)
open NativeC10Projection (Derived project)
open NativeC10Manifest (Body Key Trust Manifest Signed Located Catalog Controller)
open Iroha (AccountId)

structure Policy where
  limit : Nat
  c10Profile : Bytes
  publisher : Key → Option AccountId
  controller : Key → AccountId → Option Controller
  binds : AccountId → Bytes → Bool
  verify : Bytes → Bytes → Bytes → Bool

def encode (files : List Loaded) (codes : List Nat) (limit : Nat) (b : Body) :
    Option Bytes := do
  let packet ← parse limit b.complete
  guard (projection packet = some b.fields)
  let code ← b.fields.code
  let file ← resolve files codes code
  guard (project file code = some packet)
  return b.complete

def trust (files : List Loaded) (codes : List Nat) (p : Policy) : Trust :=
  ⟨p.c10Profile,p.publisher,p.controller,p.binds,encode files codes p.limit,p.verify⟩

structure Encoded (files : List Loaded) (limit : Nat) (b : Body) (raw : Bytes) : Prop where
  message : raw = b.complete
  content : ∃ packet file code, Canonical limit raw packet ∧
    projection packet = some b.fields ∧ b.fields.code = some code ∧
    file ∈ files ∧ digest file = code ∧ Derived file code packet

variable {files : List Loaded} {codes : List Nat} {limit : Nat} {b other : Body} {raw : Bytes}
  {packet : Slots} {p : Policy} {k : Key} {m : Manifest} {f : Loaded}
  {c : Catalog} {t : CodeC10Selectors.Table}

theorem exact (ok : Verified files codes) :
    encode files codes limit b = some raw ↔ Encoded files limit b raw := by
  constructor
  · intro pass
    obtain ⟨data,found,h⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨_,agree,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨id,key,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨file,get,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,link,r⟩ := Option.bind_eq_some_iff.mp h
    have a : projection data = some b.fields := by
      by_cases same : projection data = some b.fields
      · exact same
      · simp [guard,same] at agree
    have d : project file id = some data := by
      by_cases same : project file id = some data
      · exact same
      · simp [guard,same] at link
    have resolved := (CodeC10Registry.select ok).mp get
    cases Option.some.inj r
    exact ⟨rfl,data,file,id,NativeC10Envelope.exact.mp found,a,key,resolved.1,resolved.2,
      NativeC10Projection.derived.mp d⟩
  · rintro ⟨rfl,data,file,id,framed,a,key,mem,code,built⟩
    have located := (CodeC10Registry.select (k := id) (x := file) ok).mpr ⟨mem,code⟩
    simp [encode,NativeC10Envelope.exact.mpr framed,a,key,located,guard,
      NativeC10Projection.derived.mpr built]

theorem budget (tooLarge : limit < b.complete.length) :
    encode files codes limit b = none := by
  simp [encode,parse,Nat.not_le_of_gt tooLarge]

theorem determined {others : List Loaded} {cap : Nat}
    (left : Encoded files limit b raw) (right : Encoded others cap other raw) : b = other := by
  obtain ⟨rfl,x,_,_,a,typed,_⟩ := left
  obtain ⟨same,y,_,_,r,check,_⟩ := right
  have eq : x = y := NativeC10Envelope.unique a
    ⟨a.admitted,r.payload,r.lengths,r.exactBytes⟩
  subst y
  have fields := Option.some.inj (typed.symm.trans check)
  cases b; cases other
  congr

theorem altered (ok : Verified files codes) (one : encode files codes limit b = some raw)
    (changed : other ≠ b) : encode files codes limit other ≠ some raw := by
  intro two
  exact changed (determined ((exact ok).mp two) ((exact ok).mp one))

/-- The signature predicate is applied to the entire canonical frame.
The publication lookup and the digest proof choose the same image. -/
structure Published (p : Policy) (k : Key) (m : Manifest) (f : Loaded)
    (t : CodeC10Selectors.Table) : Prop where
  evidence : ∃ account sig, p.publisher k = some account ∧ m.provenance = some sig ∧
    p.verify sig.key m.body.complete sig.signature = true ∧
    ((p.controller k account = some .single ∧ p.binds account sig.key = true) ∨
      ∃ members, p.controller k account = some (.multisig members) ∧ sig.key ∈ members)
  image : digest f = k.code
  fields : m.body.fields = NativeC10Manifest.expected k t
  payload : ∃ packet, Canonical p.limit m.body.complete packet ∧
    projection packet = some m.body.fields ∧ Derived f k.code packet

theorem published (ok : Verified files codes)
    (located : Located (trust files codes p) files c k f t m) :
    Published p k m f t := by
  obtain ⟨a,sig,msg,account,provenance,encoded,valid,permitted⟩ := located.signer.evidence
  obtain ⟨rfl,packet,file,code,canonical,typed,key,mem,bound,image⟩ := (exact ok).mp encoded
  have codeEq : code = k.code := Option.some.inj
    (key.symm.trans (congrArg NativeC10Manifest.Fields.code located.fields))
  rw [codeEq] at bound image
  have same := located.unique ok mem bound
  subst file
  exact ⟨⟨a,sig,account,provenance,valid,permitted⟩,located.key,located.fields,
    packet,canonical,typed,image⟩

theorem Published.stable {q : Policy} {v : Manifest} {u : CodeC10Selectors.Table} {l : Key}
    (one : Published p k m f t) (two : Published q l v f u) : m.body = v.body := by
  obtain ⟨x,a,proj,first⟩ := one.payload
  obtain ⟨y,b,typed,second⟩ := two.payload
  rw [← one.image] at first
  rw [← two.image] at second
  have same := Option.some.inj ((NativeC10Projection.derived.mpr first).symm.trans
    (NativeC10Projection.derived.mpr second))
  subst y
  have flds := Option.some.inj (proj.symm.trans typed)
  have complete := a.exactBytes.trans b.exactBytes.symm
  change Body.mk m.body.fields m.body.complete = Body.mk v.body.fields v.body.complete
  rw [flds,complete]

theorem Published.method (one : Published p k m f t)
    {pre post : List CodeC10Selectors.Row} {row : CodeC10Selectors.Row}
    (atRow : t.rows = pre ++ row :: post) :
    ∃ packet data left raw right, Canonical p.limit m.body.complete packet ∧
      NativeC10Values.require packet.entries = some data ∧
      NativeC10Values.sequence data = some (left ++ raw :: right) ∧
      left.length = pre.length ∧
      NativeC10Descriptors.entry raw = some (NativeC10Manifest.descriptor row) := by
  obtain ⟨packet,canonical,proj,_⟩ := one.payload
  obtain ⟨data,rs,rows,read,es,values,same⟩ := (NativeC10Descriptors.projected proj).methods
  rw [one.fields,NativeC10Manifest.expected,atRow] at same
  simp only [List.map_append,List.map_cons,Option.some.injEq] at same
  rw [← same] at values
  obtain ⟨left,raw,right,items,len,hit,_⟩ := NativeC10Descriptors.occurrence values
  exact ⟨packet,data,left,raw,right,canonical,read,by rw [es,items],by simpa using len,hit⟩

theorem Published.grant (one : Published p k m f t)
    {pre post : List String} {name : String}
    (atRow : t.permissions = pre ++ name :: post) :
    ∃ packet left raw right, Canonical p.limit m.body.complete packet ∧
      NativeC10Values.sequence packet.permissions = some (left ++ raw :: right) ∧
      left.length = pre.length ∧
      NativeC10Descriptors.permission raw = some (name,.instanceOnly) := by
  obtain ⟨packet,canonical,proj,_⟩ := one.payload
  obtain ⟨rs,es,values⟩ := (NativeC10Descriptors.projected proj).permissions
  rw [one.fields,NativeC10Manifest.expected,atRow] at values
  simp only [List.map_append,List.map_cons] at values
  obtain ⟨left,raw,right,items,len,hit,_⟩ := NativeC10Descriptors.occurrence values
  exact ⟨packet,left,raw,right,canonical,by rw [es,items],by simpa using len,hit⟩

end SoraSwap.NativeC10Publisher
