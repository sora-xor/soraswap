/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillRelease

/-!
Construct a receipt for any successful nonempty swap invocation in the
audited journal. Derive the live host fields from its approved venue.
Any allocated replay address works. The raw proposal and the gate on its
publication refer to the same ledger occurrence and the same image.
-/
namespace SoraSwap.CodeFillEvidence
open CodePolicy (Loaded)
open CodeRouteAttribution (History Source Audited)
open CodePoolSettlement (Result venue)
open CodePoolApproval (caller)
open CodeQuoteEval (Inputs)
open CodePoolExecution (Snapshot)
open CodePoolBundle (Checked)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)
open CodeFillBatch (Payment release Protected)
open CodeFillRelease (trade)
open CodePublicFrame (Names)
open CodePoolPrivacy (Chunks)
open MultiSigner (Step Call ledger)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open FillRoute (commit observe)
open SignerTimeline (Population)

variable {p : Population} {n : Nat} {h : History p n} {host : CodeBinEval.Host}
  {x router : Loaded} {s : Source p n} {u z : SwapHistory.State n} {t : Trace}
  {rows : List Row}

def inputs (h : History p n) (s : Source p n) (scratch : Nat → Nat → Nat) : Inputs :=
  let v := venue h s
  ⟨fun k => match k with
    | 0 => (caller v s.route s.amounts).val
    | 15 => v.vault.val
    | 58 => v.asset true
    | 60 => v.asset false
    | _ => 0,fun _ => true,fun _ => none,scratch⟩

theorem snapshot (paid : Result x router host h s u z t rows) (scratch : Nat → Nat → Nat) :
    Snapshot (venue h s) (inputs h s scratch) (caller (venue h s) s.route s.amounts) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,paid.applied.fresh.valid paid.before.2.1⟩
  unfold caller
  split
  · rename_i via
    exact (paid.applied.priced.middle via).2
  · exact paid.applied.priced.outside

structure Context (n : Nat) where
  scratch : Nat → Nat → Nat
  handle : Trace → Nat
  allocated : ∀ t, Allocated (handle t)
  old : Heap
  regs : Reg
  names : Names n
  scope : String
  codecs : ResponseTokens.Codecs
  creds : ClientEcho.Credentials
  idle : List Nat
  texts : List String

def receipt (image : Checked x) (paid : Result x router host h s u z t rows)
    (c : Context n) : Payment :=
  ⟨p,n,h,s,x,router,host,u,z,t,rows,image,paid,inputs h s c.scratch,snapshot paid c.scratch,
    c.handle,c.old,c.regs,c.allocated t,c.names,c.scope,c.codecs,c.creds,c.idle,c.texts⟩

def Verified (a : Payment) :=
  let v := venue a.h a.s
  let action := CodeFillJournal.stage a.x a.h a.s a.u a.e a.handle a.old a.r
  (∃ draft, action = some draft ∧ draft.ops = a.s.call.inv.ops ∧
    draft.used = a.s.amounts.used ∧ draft.paid = a.s.amounts.paid) ∧
  commit a.h.pool.market.auth (observe v.base a.u) action = observe v.base a.z ∧
  (∀ auth, Ledger.run auth a.u.ledger a.s.call.inv.ops = none →
    commit auth (observe v.base a.u) action = observe v.base a.u) ∧
  (trade a).ops = a.s.call.inv.ops ∧
  ∀ (prior later files : Chunks),
    (release [a] prior later = some files ↔
      files = prior ++ (trade a).render ++ later ∧ a.scan files = true) ∧
    (release [a] prior later = some files → Protected a (files.map Prod.snd).flatten)

theorem verified (a : Payment) : Verified a := by
  obtain ⟨draft,committed,failed⟩ :=
    CodeFillJournal.settled a.image a.result a.snap a.handle a.old a.r a.region
  refine ⟨draft,committed,failed,(CodeFillRelease.receipt a).2,?_⟩
  intro prior later files
  have shape : a.render = (trade a).render :=
    CodeFillPublic.rendered a.result a.names a.scope
  constructor
  · rw [CodeFillBatch.released]
    simp [CodeFillBatch.render,shape]
  · intro passed
    exact (CodeFillBatch.protectedOutput passed).2.2 a (by simp)

theorem each {files : List Loaded} {roles : List AssetAccess.Entry}
    {hash : CodeTargets.Hash} {dir : CodeTargets.Directory}
    (pools : CodePoolBundle.Bundle files roles) (routes : CodeRouteBundle.Bundle files roles hash dir)
    (bins : CodeBinBundle.Bundle files roles) (sc : CodeBinOffer.Scales host h.pool.terms)
    (ok : Audited h)
    (pool : ∀ k, (h.policy.users k).resolve h.pool.poolAddress = some CodePoolABI.owner)
    {l r : List (Step p n)} {y : Call n} {after : Ledger.State n}
    (split : h.steps = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger h.start.ledger l) y.inv.ops = some after)
    (active : y.inv.ops ≠ []) :
    ∃ x ∈ files, ∃ router ∈ files, ∃ s u z t rows, s.before = l ∧ s.call = y ∧
      s.after = r ∧ s.settled = after ∧ ∃ (image : Checked x)
        (paid : Result x router host h s u z t rows), ∀ c : Context n,
        Verified (receipt image paid c) ∧
        (CodeFillPublic.fields h s c.names c.scope).ops = y.inv.ops := by
  obtain ⟨x,inside,router,member,image,_,_,s,u,z,t,rows,before,call,tail,last,paid⟩ :=
    CodePoolDisclosure.bundled pools routes bins sc ok pool split ran active
  refine ⟨x,inside,router,member,s,u,z,t,rows,before,call,tail,last,image,paid,fun c =>
    ⟨verified _,?_⟩⟩
  rw [CodeFillPublic.movements paid,call]

end SoraSwap.CodeFillEvidence
