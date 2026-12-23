/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Hook
import NativeC10Publisher

/-!
A publisher's signature is checked on one complete, image-derived
payload. For every journal position and every ancestor, link that
payload across opening, pre-state and post-state. The provenance
witness itself may change without changing any of the signed bytes.
-/
namespace SoraSwap.NativeC10Provenance
open NativeC10Registered (verify OnNetwork)
open NativeC10Registry (Attested Address)
open NativeC10Backed (Backed)
open NativeC10Identity (Snapshot)
open NativeC10Publisher (Policy Published trust published)
open NativeC10Manifest (Manifest)
open CodeC10Policy (Loaded)
open CodeC10Registry (Verified digest image)
open NativeC10Registry (Context Capture observe)
open NativeC10Admission (launch)
open NativeC10Backed (History)
open NativeC10Invocation (Joined)
open NativeC10Disclosure (reconstruct)
open NativeC10Selection (method)
open NativeC10Deployment (Certified)
open NativeC10Route (Site Reached)
open NativeC10Authority (path)
open NativeC10Single (Single count)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Audit (Prefixes)
open NativeC10Privacy (View)
open NativeC10Protection (Protected)
open NativeC10Authority (Invocation)
open NativeC10Live (Audited Observe)
open NativeC10Gate (project Evidence)
open NativeC10Verification (Public publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store Call)
open NativeDirect (Row segments)
open NativeEffects (trace)
open CodeC10HostQueue (Input State Pricing change stamp)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open MultiSigner (journal)


variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {tr : View n} {limit : AssetKey → Nat}
  {protect : AccountId → Bool} {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word} {xs ys : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}
  {captures : List (List Site)}

variable {pol : Policy} {x : Snapshot} {st u : NativeC10Registry.State}
  {actor : AccountId} {nested : Bool} {f g : Loaded} {a b : Manifest} {j k : UInt64}

structure Seal (pol : Policy) (files : List Loaded) (ctx : Context) (st : NativeC10Registry.State)
    (x : Snapshot) (j : UInt64) (f : Loaded) (a : Manifest) : Prop where
  address : Address ctx st x.address j
  file : f ∈ files
  stored : st.catalog.stored ⟨j,x.code⟩ = some (image f)
  registered : st.catalog.registered ⟨j,x.code⟩ = some a
  method : ∃ t pre row post, Published pol ⟨j,x.code⟩ a f t ∧
    t.rows = pre ++ row :: post ∧ row.selector = x.entry ∧ row.authorization = x.auth

theorem attestation (ok : Verified files codes) (fixed : ctx.publication = trust files codes pol)
    (h : Attested files ctx enc st x nested actor) : ∃ j f a, Seal pol files ctx st x j f a := by
  obtain ⟨space,file,t,record,row,addr,located,mem,_,entry,auth,_⟩ := h.selected
  obtain ⟨left,right,split⟩ := List.append_of_mem mem
  rw [fixed] at located
  exact ⟨space,file,record,addr,located.localFile,located.stored,located.catalog,
    t,left,row,right,published ok located,split,entry,auth⟩

theorem Seal.key (h : Seal pol files ctx st x j f a) : digest f = x.code := by
  obtain ⟨_,_,_,_,signed,_⟩ := h.method
  exact signed.image

theorem Seal.stable {other : Policy} {next : Context} (ok : Verified files codes)
    (one : Seal pol files ctx st x j f a) (two : Seal other files next u x k g b) :
    j = k ∧ f = g ∧ a.body = b.body := by
  have space := UInt64.toNat_inj.mp
    (Option.some.inj (one.address.decoded.symm.trans two.address.decoded))
  have eq := CodeC10Registry.unique ok one.file two.file (one.key.trans two.key.symm)
  subst g
  obtain ⟨_,_,_,_,first,_⟩ := one.method
  obtain ⟨_,_,_,_,last,_⟩ := two.method
  exact ⟨space,rfl,first.stable last⟩

def Across (pol : Policy) (files : List Loaded) (ctx : Context)
    (start prior next : NativeC10Registry.State) (x : Snapshot) (f : Loaded) :=
  ∃ space initial first last,
    Seal pol files ctx start x space f initial ∧
    Seal pol files ctx prior x space f first ∧
    Seal pol files ctx next x space f last ∧
    initial.body = first.body ∧ first.body = last.body

theorem across {initial : NativeC10Registry.State}
    (ok : Verified files codes) (fixed : ctx.publication = trust files codes pol)
    (h : NativeC10Admission.Frame files ctx enc i initial st u x nested actor) :
    ∃ file, Across pol files ctx initial st u x file := by
  obtain ⟨space,file,v,opening⟩ := attestation ok fixed h.queued
  obtain ⟨d,g,a,first⟩ := attestation ok fixed h.before
  obtain ⟨e,y,b,last⟩ := attestation ok fixed h.after
  obtain ⟨rfl,rfl,left⟩ := opening.stable ok first
  obtain ⟨rfl,rfl,right⟩ := first.stable ok last
  exact ⟨file,space,v,a,b,opening,first,last,left,right⟩

def Journal (pol : Policy) (files : List Loaded) (codes : List Nat) (ctx : Context)
    (states : Capture) (i : Invocation) (enc : Encoding) (chain : UInt16) (m : Layout n)
    (d : Domains) (w : Store) (r : Run n Word) (tr : View n) :=
  ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e prior c native a b parents leaf,
      r.calls[before.length]? = some event ∧ tr.host.rows[before.length]? = some e ∧
      Backed files codes ctx states i enc chain m d w r before row after
        event e prior c native a b parents leaf ∧
      Across pol files ctx (states 0 w) (states before.length a) (states (before.length+1) b)
        leaf event.image ∧
      ∀ pre snap post, path i e.origin = some (pre ++ snap :: post) →
        ∃ file, Across pol files ctx (states 0 w) (states before.length a)
          (states (before.length+1) b) snap file

theorem authenticate (ok : Verified files codes) (fixed : ctx.publication = trust files codes pol)
    (h : History files codes ctx states i enc chain m d w r tr) :
    Journal pol files codes ctx states i enc chain m d w r tr := by
  intro before row after cut
  obtain ⟨event,e,prior,c,native,a,b,parents,leaf,ev,host,backed⟩ := h before row after cut
  refine ⟨event,e,prior,c,native,a,b,parents,leaf,ev,host,backed,?_,?_⟩
  · obtain ⟨file,stable⟩ := across ok fixed (backed.frames parents leaf [] backed.trail).1
    have ⟨_,_,_,_,initial,_⟩ := stable
    obtain ⟨_,_,_,_,loc⟩ := backed.first.evidence
    have eq := CodeC10Registry.unique ok initial.file loc.localFile (initial.key.trans loc.key.symm)
    exact eq ▸ stable
  · intro pre snap post found
    exact across ok fixed (backed.frames pre snap post found).1

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (hashes : CodeC10Registry.Verified files codes)
    (fixed : ctx.publication = trust files codes pol)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (seen : ∀ hs ∈ captures, ∀ h ∈ hs, Reached files h)
    (pass : verify files codes table ctx states i enc m protect limit d w r.d.network query fees s names lit
      (count r.xs) captures (publicInput r xs) (project enc chain r) tr = true) :
    ∃ v cs rs log call a req front rest,
      Certified files bundle i (observe files codes ctx enc states)
        m protect limit d w v enc chain r xs tr cs rs log ∧
      Single i (observe files codes ctx enc states) enc chain m d w r call a req ∧
      Joined files bundle table i (observe files codes ctx enc states) m d w enc chain r captures ∧
      Journal pol files codes ctx states i enc chain m d w r tr ∧
      (∃ j file record, Seal pol files ctx (states 0 w) i.root j file record) ∧
      (∀ storage result, NativeC10Hook.Atomic i (observe files codes ctx enc states) states
        storage m d w result tr.host.rows v log) ∧
      OnNetwork ctx i tr r req ∧
      r.xs = front ++ .invoke call :: rest ∧
      WriterBody.Released r.d.users front a.ticket.key req (WriterBody.input a.ticket) ∧
      (∀ j, SignerTimeline.Event.exposeKey a.ticket.key ∉ (MultiSigner.events r.xs).take j) ∧
      project enc chain r = reconstruct i (r.d.users a.ticket.key).account
        a.ticket.signature.root (r.calls.map method) ∧
      verify files codes table ctx states i enc m protect limit d w ctx.network query fees s names lit 1 captures
        (publicInput r xs) (reconstruct i (r.d.users a.ticket.key).account
          a.ticket.signature.root (r.calls.map method)) tr = true := by
  obtain ⟨v,cs,rs,log,call,approval,req,front,rest,cert,one,routes,backed,more⟩ :=
    NativeC10Registered.accepted ok hashes selectors h events ready valid start prior aligned seen pass
  obtain ⟨_,_,live⟩ := NativeC10Authority.root_iff.mp cert.live.initial
  have root := NativeC10Registry.attested (ctx := ctx) (s := states 0 w) (enc := enc)
    ok hashes cert.selectors live
  exact ⟨v,cs,rs,log,call,approval,req,front,rest,cert,one,routes,
    authenticate hashes fixed backed,attestation hashes fixed root,
    fun _ _ => NativeC10Hook.registered cert,more⟩

end SoraSwap.NativeC10Provenance
