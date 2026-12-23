/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10GrantCheck
import NativeC10EdPublisher

/-!
Join the physical row, the activation and the published writer at the
same prefix of calls. A delegated payer is always distinct from the
executing contract, even on a transfer back to the source.
-/
namespace SoraSwap.NativeC10Delegated
open CodeC10Policy (Loaded)
open CodeC10Events (Event)
open CodeC10HostQueue (Effect)
open CodeC10HostFrame (Word)
open CodeC10Exposure (Run)
open NativeC10Registry (Context Capture observe)
open NativeC10Address (subject)
open NativeC10Authority (Invocation path)
open NativeC10Admission (launch)
open NativeC10Identity (Snapshot)
open NativeOwnerRules (Encoding)
open NativeProgram (Store Call)
open NativeScale (Layout)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Deployment (Certified)
open Iroha (AccountId AssetKey LedgerEvent)
open MultiSigner (journal)

open NativeC10Controller (History policy)
open NativeC10Publisher (trust)
open NativeC10GrantCheck (Positions)
open NativeC10Delegation (Exact Basis submitted)
open NativeC10Routing (usable rules)
open NativeC10Archive (SignedAt Verified)
open NativeDirect (Row)
open NativeWallet (paid)
open SigningFiles (Bytes)

variable {n : Nat}

structure Writer (files : List Loaded) (codes : List Nat) (messages : List Bytes)
    (hist : History) (ctx : Context) (states : Capture) (i : Invocation)
    (enc : Encoding) (chain : UInt16) (m : Layout n) (d : Domains)
    (w : Store) (r : Run n Word) (tr : View n) (cs : List Call) (rs : List Row)
    (before : List (MultiSigner.Row n)) (row : MultiSigner.Row n)
    (after : List (MultiSigner.Row n)) (event : Event Word String) (e : Effect n)
    (c : Call) (native : Row) (a b : Store) (parents : List Snapshot) (leaf : Snapshot) : Prop where
  eventAt : r.calls[before.length]? = some event
  effectAt : tr.host.rows[before.length]? = some e
  callAt : cs[before.length]? = some c
  nativeAt : rs[before.length]? = some native
  position : NativeC10Journal.Position i (observe files codes ctx enc states) enc chain m d w r
    before row after event e (cs.take before.length) c native a b
  scope : usable m (rules a) e.instruction
  trail : path i e.origin = some (parents ++ [leaf])
  actor : native.actor = subject enc leaf.address
  published : SignedAt hist files codes messages enc ctx (states 0 w) (states before.length a)
    (states (before.length+1) b) leaf event.image

variable {files : List Loaded} {codes : List Nat} {messages : List Bytes}
  {tables : List CodeC10Selectors.Table} {ctx : Context} {states : Capture}
  {i : Invocation} {enc : Encoding} {chain : UInt16} {hist : History}
  {m : Layout n} {d : Domains} {w z : Store} {r : Run n Word}
  {tr : View n} {protect : AccountId → Bool} {limit : AssetKey → Nat}
  {cs : List Call} {rs : List Row} {log : List LedgerEvent}
  {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {xs : List (CodeC10HostQueue.Input n)} {before after : List (MultiSigner.Row n)}
  {row : MultiSigner.Row n} {strict : Bool} {k : AssetKey}
  {event : Event Word String} {e : Effect n} {c : Call} {native : Row} {a b : Store}
  {parents : List Snapshot} {leaf : Snapshot}

theorem writer (archive : Verified files codes tables messages)
    (coverage : CodeC10Coverage.Verified files bundle table)
    (fixed : ctx.publication = trust files codes (policy enc hist))
    (cert : Certified files bundle i (observe files codes ctx enc states)
      m protect limit d w z enc chain r xs tr cs rs log)
    (start : ∀ e ∈ tr.host.rows, launch files codes ctx enc i (states 0 w) e.origin = true)
    (grants : Positions strict i.caller m d w tr.host.rows cs rs)
    (cut : journal r.s r.xs = before ++ row :: after) :
    ∃ event e c native a b parents leaf,
      Writer files codes messages hist ctx states i enc chain m d w r tr cs rs before row after
        event e c native a b parents leaf ∧
      NativeC10GrantCheck.permits strict i.caller a native.actor native.segment.operation = true := by
  obtain ⟨event,e,left,right,pre,c,post,early,native,late,a,b,hit,valid,rows,len,calls,items,atIndex,pos⟩ :=
    cert.atRow _ _ _ cut
  have effect : tr.host.rows[before.length]? = some e := by rw [rows,← len]; simp
  have called : cs[before.length]? = some c := by rw [calls,← pos.order]; simp
  have actual : rs[before.length]? = some native := by rw [items,← atIndex]; simp
  have prefixEq : cs.take before.length = pre := by rw [calls,← pos.order,List.take_left]
  obtain ⟨x,_,_,_,callAt,rowAt,prior,_,scope,_,permitted⟩ := grants _ _ effect
  cases Option.some.inj (called.symm.trans callAt)
  cases Option.some.inj (actual.symm.trans rowAt)
  rw [prefixEq,pos.prior] at prior
  cases prior
  have ok := archive.registry
  have mem : e ∈ tr.host.rows := by simp [rows]
  have queued := cert.live.queued e mem
  have initial := start e mem
  obtain ⟨parents,leaf,trail,_⟩ := pos.first.leaf
  have actor : NativeC10Routing.actor e = subject enc leaf.address :=
    NativeC10Admission.chain (ctx := ctx) (s := states 0 w) (enc := enc)
      coverage ok cert.selectors queued trail
  have who := pos.actor.2.trans actor
  have frame := NativeC10Admission.frame coverage ok cert.selectors queued initial
    pos.first.authorized pos.last.authorized (show path i e.origin = some (parents ++ leaf :: []) from trail)
  obtain ⟨file,stable⟩ := NativeC10Provenance.across ok fixed frame
  have ⟨_,_,_,_,opening,_⟩ := stable
  obtain ⟨_,_,_,_,loc⟩ := (NativeC10Backed.writer coverage ok cert.selectors valid pos.first trail).evidence
  have eq := CodeC10Registry.unique ok opening.file loc.localFile (opening.key.trans loc.key.symm)
  subst file
  exact ⟨event,e,c,native,a,b,parents,leaf,⟨hit,effect,called,actual,by rw [prefixEq]; exact pos,
    scope,trail,who,NativeC10Archive.signedAt archive stable⟩,permitted⟩

structure Enforced (strict : Bool) (caller : AccountId) (k : AssetKey) (op : LedgerEvent)
    (w : Store) (c : Call) (r : Row) : Prop where
  payer : k.account = caller
  separate : r.actor ≠ k.account
  physical : r.segment.operation = op
  scope : k.scope = .global
  key : submitted c = some k
  native : Basis w r.actor k k op
  grant : Exact w r.actor k op = true ∨ NativeC10Delegation.Alternative w r.actor k op
  strictGrant : strict = true → Exact w r.actor k op = true

variable {pk : SigningBoundary.Seed}

theorem enforced
    (link : Writer files codes messages hist ctx states i enc chain m d w r tr cs rs
      before row after event e c native a b parents leaf)
    (permitted : NativeC10GrantCheck.permits strict i.caller a native.actor native.segment.operation = true)
    (signer : k.account = NativeOwnerRules.owner enc pk)
    (debit : 0 < paid k (m.event row.op)) (payer : k.account = i.caller) :
    Enforced strict i.caller k (m.event row.op) a c native := by
  have other : native.actor ≠ k.account := by
    rw [link.actor,signer]
    exact NativeC10Address.separate _ _ _
  have physical := link.position.operation.2.2
  rw [← physical] at debit
  obtain ⟨global,key,basis,grant⟩ := NativeC10Delegation.dispatched
    link.position.dispatched link.scope link.position.step debit other
  rw [← physical]
  exact ⟨payer,other,rfl,global,key,basis,grant,
    NativeC10GrantCheck.checked.mp permitted k debit payer⟩

/-- The direct-owner policy cannot witness this positive payment.
A change to the native actor alone would also change the deployed trail. -/
theorem incompatible {users : AccountId → Bool}
    (link : Writer files codes messages hist ctx states i enc chain m d w r tr cs rs
      before row after event e c native a b parents leaf)
    (signer : k.account = NativeOwnerRules.owner enc pk) (debit : 0 < paid k (m.event row.op))
    (covered : users k.account = true) : NativeDirect.direct users rs = false := by
  apply Bool.eq_false_iff.mpr
  intro direct
  rw [← link.position.operation.2.2] at debit
  have actor := NativeDirect.direct_iff.mp direct native (List.mem_of_getElem? link.nativeAt)
    k debit covered
  rw [link.actor,signer] at actor
  exact NativeC10Address.separate _ _ _ actor

end SoraSwap.NativeC10Delegated
