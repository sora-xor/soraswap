/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10User

/-!
In an authenticated history the batch
is recovered from the posted call even when the trace includes unrelated
observations on either side of the invocation.
-/
namespace SoraSwap.NativeC10Batch
open NativeC10Controller (History)
open NativeC10Consent (Users guarded)
open NativeC10Registry (Context Capture observe)
open NativeC10Route (Site)
open NativeC10Single (count)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open NativeEffects (trace)
open CodeC10HostQueue (Input State)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)
open MultiSigner (journal)

variable {n : Nat}

open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs : List (Input n)} {s : State n} {captures : List (List Site)}

variable {hist : History} {strict : Bool} {call : MultiSigner.Call n} {a : AssetPermit.Approval n}
  {req : Accepted}

open NativeC10Payment (Receipt)
open NativeOwnerRules (owner)
open MultiSigner (Step invocations events ledger)
open SignerTimeline (Population Event)
open PostedHistory (Batch posted batch)
open NativeC10Settlement (tagged)
open NativePosting (Tagged selected auxiliary Reconciled)
open NativeWallet (paid)
open Native (debit)

variable {p : Population} {steps : List (Step p n)} {app : Ledger.State n}

theorem quiet (empty : invocations steps = []) (app : Ledger.State n) :
    posted app steps = [] := by
  induction steps with
  | nil => rfl
  | cons first steps ih =>
    cases first with
    | observe e =>
      have done := ih empty
      cases e with
      | send _ msg => cases msg <;> exact done
      | _ => exact done
    | invoke _ => simp [invocations] at empty

theorem singleton (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    : posted r.s r.xs = [batch call] := by
  obtain ⟨front,rest,cut,_⟩ := receipt.released
  have attempts : count r.xs = 1 := by rw [count,receipt.browser.one]; rfl
  obtain ⟨left,right,_⟩ := NativeC10Single.isolate attempts cut
  have run := receipt.browser.executed
  have active := receipt.browser.nonempty
  rw [receipt.browser.operations] at active
  rw [← (NativeC10Single.quiet left r.s).2] at run
  rw [PostedHistory.occurrence cut run active,quiet left,quiet right]
  rfl

structure Paid (chain : UInt16) (p : Population) (steps : List (Step p n)) (b : Batch n)
    (id : Nat) (req : Accepted) : Prop where
  tag : b.tag = some (id,req.val)
  evidence : ∃ delivery sig, Event.send id (.browser delivery) ∈ events steps ∧
    req.val = delivery.sent.req ∧ BrowserSubmission.Bound delivery sig ∧
    EdDelivery.Bound delivery.sent sig
  authority : BodyCodec.decode req.val.body "authority" =
    some (Authority.Projection.authority chain (p.verification id))

structure Piece (chain : UInt16) (p : Population) (enc : Encoding) (m : Layout n) (protect : Users)
    (s : Ledger.State n) (w v : Store) (steps : List (Step p n))
    (lines : List Tagged) (b : Batch n) : Prop where
  signedBy : SharedSeries.Signed s steps
  credentials : NativeC10User.localCheck (events steps) = true
  postedOnce : posted s steps = [b]
  signer : ∃ id req, Paid chain p steps b id req ∧
    ∀ op ∈ b.ops, ∀ key, 0 < paid key (m.event op) → protect key.account = true →
      key.account = owner enc (p.verification id)
  ledger : Reconciled w.numeric.ledger lines v.numeric.ledger
  journal : selected lines = b.ops.map m.event
  zero : ∀ (k : AssetKey), protect k.account = true → auxiliary debit k w.numeric.ledger lines = 0

theorem piece (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (h : Checked files bundle names lit r)
    (auth : NativeC10User.localCheck (events r.xs) = true)
    (signatures : NativeC10User.verify (NativeC10User.packets enc i.caller (events r.xs)) = true) :
    Piece chain r.p enc m protect r.s w v r.xs (tagged rs) (batch call) := by
  have att := NativeC10User.attested receipt h auth signatures
  have settled := receipt.native.history.endState
  have operations : (batch call).ops = ops r := receipt.browser.operations.symm
  refine ⟨SharedSeries.signed_at h.audit.audit,auth,singleton receipt,?_,settled.ledger,
    by rw [operations]; exact settled.ordered,?_⟩
  · obtain ⟨front,rest,delivery,sig,cut,seen,_,same,_,bound,pair,_⟩ := att.release
    have mem : Event.send a.ticket.key (.browser delivery) ∈ events r.xs := by
      rw [cut,show events (front ++ .invoke call :: rest) = events front ++ events rest by simp [events]]
      exact List.mem_append_left _ seen
    refine ⟨a.ticket.key,req,⟨by simp [batch,receipt.browser.identified],
      ⟨delivery,sig,mem,same,bound,pair⟩,?_⟩,?_⟩
    · obtain ⟨head,tail,first⟩ := List.exists_cons_of_ne_nil
        (show journal r.s r.xs ≠ [] by
          intro empty
          exact receipt.browser.nonempty (by simp [ops,empty]))
      have row := NativeC10Approval.line h receipt.browser (before := []) (row := head) (after := tail) first
      rw [row.body,row.profile]
    · intro op inside key charge guard
      rw [operations] at inside
      exact (receipt.safe.payer op inside key charge (by simp [guarded,guard])).trans att.ownerKey
  · intro key guard
    exact receipt.safe.zero key (by simp [guarded,guard])

end SoraSwap.NativeC10Batch
