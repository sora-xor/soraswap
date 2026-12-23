/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Admission
import NativeC10Disclosure

/-!
Bind the exact file and entry of a journal writer to a registration
in the derived address's own dataspace. The native actor is the
non-signing protocol account of that address.
-/
namespace SoraSwap.NativeC10Backed
open CodeC10Policy (Loaded)
open CodeC10Events (Event Valid)
open CodeC10HostQueue (Stamp Effect)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open CodeC10Registry (image digest)
open NativeC10Registry (Context State Capture world observe registered)
open NativeC10Address (subject dataspace)
open NativeC10Authority (Invocation path)
open NativeC10Admission (Frame launch)
open NativeC10Identity (Snapshot)
open NativeC10Gate (Identified)
open NativeOwnerRules (Encoding)
open NativeProgram (Store Call)
open NativeScale (Layout)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Deployment (Certified)
open Iroha (AccountId AssetKey LedgerEvent)
open MultiSigner (journal)

structure Writer (files : List Loaded) (ctx : Context) (s : State)
    (x : Snapshot) (event : Event Word String) : Prop where
  entry : x.entry = event.entry.method
  exactCode : x.code = digest event.image
  evidence : ∃ space t m, NativeC10Registry.Address ctx s x.address space ∧
    NativeC10Manifest.Located ctx.publication files s.catalog ⟨space,x.code⟩ event.image t m

variable {files : List Loaded} {codes : List Nat} {ctx : Context} {enc : Encoding}
  {i : Invocation} {s : State} {x : Snapshot} {stamp : Stamp} {pre : List Snapshot}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {event : Event Word String}

theorem writer (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (valid : Valid files event)
    (auth : Identified i stamp (world files codes ctx enc s) event)
    (found : path i stamp = some (pre ++ [x])) :
    Writer files ctx s x event := by
  obtain ⟨a,selected,matched,_⟩ := auth.writer selectors valid found
  have loc : CodeC10Chain.Location files a event.image event.entry :=
    ⟨valid.file,valid.root,matched.named⟩
  obtain ⟨_,_,_,manifest,entry,_⟩ := NativeC10Route.bound coverage.delivery.chain selected loc
  obtain ⟨space,f,t,m,addr,stored,name⟩ := registered
    (ctx := ctx) (s := s) (name := x.address) (code := x.code) ok manifest
  have eq := CodeC10Selectors.unique (name := fun z => z.file.owner)
    coverage.names stored.localFile valid.file name
  subst f
  exact ⟨entry,stored.key.symm,space,t,m,addr,stored⟩

theorem Writer.bytes (hit : Writer files ctx s x event) :
    ∃ space, dataspace x.address = some space.toNat ∧
      s.catalog.stored ⟨space,x.code⟩ = some (image event.image) ∧
      x.code = NoritoChecksum.read (CallArtifact.code (image event.image).bytes) := by
  obtain ⟨space,t,m,addr,stored⟩ := hit.evidence
  exact ⟨space,addr.decoded,stored.stored,
    hit.exactCode.trans (CodeDigest.exact event.image.file)⟩

/-- The same stored bytes and the same artifact key must be visible
on both sides, even if the external state provider is different. -/
theorem Writer.stable {u : State} (a : Writer files ctx s x event)
    (b : Writer files ctx u x event) :
    ∃ space, dataspace x.address = some space.toNat ∧
      s.catalog.stored ⟨space,x.code⟩ = some (image event.image) ∧
      u.catalog.stored ⟨space,x.code⟩ = some (image event.image) := by
  obtain ⟨d,one,before,_⟩ := a.bytes
  obtain ⟨d',two,after,_⟩ := b.bytes
  have eq : d = d' := UInt64.toNat_inj.mp (Option.some.inj (one.symm.trans two))
  subst d'
  exact ⟨d,one,before,after⟩

variable {n : Nat} {states : Capture} {m : Layout n} {d : Domains} {w v : Store}
  {protect : AccountId → Bool} {limit : AssetKey → Nat} {tr : View n} {chain : UInt16}
  {cs : List Call} {rs : List NativeDirect.Row} {log : List LedgerEvent}
  {r : Run n Word} {xs : List (CodeC10HostQueue.Input n)}

structure Backed (files : List Loaded) (codes : List Nat) (ctx : Context) (states : Capture)
    (i : Invocation) (enc : Encoding) (chain : UInt16) (m : Layout n) (d : Domains)
    (w : Store) (r : Run n Word) (before : List (MultiSigner.Row n)) (row : MultiSigner.Row n)
    (after : List (MultiSigner.Row n)) (event : Event Word String) (e : Effect n)
    (prior : List Call) (c : Call) (native : NativeDirect.Row) (a b : Store)
    (parents : List Snapshot) (leaf : Snapshot) : Prop where
  position : NativeC10Journal.Position i (observe files codes ctx enc states) enc chain m d w r
    before row after event e prior c native a b
  trail : path i e.origin = some (parents ++ [leaf])
  actor : c.actor = subject enc leaf.address ∧ native.actor = subject enc leaf.address
  separate : ∀ pk, native.actor ≠ NativeOwnerRules.owner enc pk
  first : Writer files ctx (states before.length a) leaf event
  last : Writer files ctx (states (before.length+1) b) leaf event
  frames : ∀ prefixFrames snap tail, path i e.origin = some (prefixFrames ++ snap :: tail) →
    Frame files ctx enc i (states 0 w) (states before.length a) (states (before.length+1) b)
      snap (!prefixFrames.isEmpty) (subject enc snap.address) ∧
    (tail.head?.map Snapshot.caller).getD native.actor = subject enc snap.address

def History (files : List Loaded) (codes : List Nat) (ctx : Context) (states : Capture)
    (i : Invocation) (enc : Encoding) (chain : UInt16) (m : Layout n) (d : Domains)
    (w : Store) (r : Run n Word) (tr : View n) :=
  ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e prior c native a b parents leaf,
      r.calls[before.length]? = some event ∧ tr.host.rows[before.length]? = some e ∧
      Backed files codes ctx states i enc chain m d w r before row after
        event e prior c native a b parents leaf

theorem history (coverage : CodeC10Coverage.Verified files bundle table)
    (ok : CodeC10Registry.Verified files codes)
    (cert : Certified files bundle i (observe files codes ctx enc states)
      m protect limit d w v enc chain r xs tr cs rs log)
    (start : ∀ e ∈ tr.host.rows, launch files codes ctx enc i (states 0 w) e.origin = true) :
    History files codes ctx states i enc chain m d w r tr := by
  intro before row after cut
  obtain ⟨event,e,left,right,pre,c,_,_,native,_,a,b,hit,valid,rows,len,_,_,_,pos⟩ :=
    cert.atRow _ _ _ cut
  have mem : e ∈ tr.host.rows := by simp [rows]
  have queued := cert.live.queued e mem
  have initial := start e mem
  obtain ⟨parents,leaf,trail,_⟩ := pos.first.leaf
  have actor : NativeC10Routing.actor e = subject enc leaf.address :=
    NativeC10Admission.chain (ctx := ctx) (s := states 0 w) (enc := enc)
      coverage ok cert.selectors queued trail
  have who := pos.actor.2.trans actor
  refine ⟨event,e,pre,c,native,a,b,parents,leaf,hit,by rw [rows,← len]; simp,pos,trail,
    ⟨pos.actor.1.trans actor,who⟩,fun pk => by rw [who]; exact NativeC10Address.separate _ _ pk,
    writer coverage ok cert.selectors valid pos.first trail,
    writer coverage ok cert.selectors valid pos.last trail,?_⟩
  intro frames snap tail found
  refine ⟨NativeC10Admission.frame coverage ok cert.selectors queued initial
    pos.first.authorized pos.last.authorized found,?_⟩
  rw [pos.actor.2]
  exact NativeC10Admission.chain (ctx := ctx) (s := states 0 w) (enc := enc)
    coverage ok cert.selectors queued found

end SoraSwap.NativeC10Backed
