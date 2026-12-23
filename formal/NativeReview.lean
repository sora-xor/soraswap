/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSwapIntent
import NativeBinding
import SoraSwap.AssetRuleIdentity
import SoraSwap.AssetOperandCoverage
import SoraSwap.SwapIntentHistory
import SoraSwap.N3xIntent

/-! Strengthen the existing compact receipt decision. Check the proposed
    path and forwarded arguments for every selected approval. Recompute
    all DLMM swap and n3x plans from independent snapshots. -/
namespace SoraSwap.NativeReview
open AssetSignatures (all)
open AssetPath (Site)
open SwapIntent (Venue Route Priced Settlement instructions review)
open NativeIntentFocus (select)
open NativeDisclosure (Receipt Verification)
open AssetIntent (Ticket)
open Iroha (AccountId LedgerEvent)
open NativeEffects (trace)
open NativeDirect (Row segments)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativePhysicalTrace (relevant)
open NativeDisclosure (capture verifier)
open NativeOwnerRules (Encoding owner)
open NativeSlice (rows)
open NativeCompact (Record produce inspect reconstruct)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Certified kinds AtSite Allowed)
open AssetABI (Signature Complete)
open AssetInstruction (Resolution Describes)
open AssetPermit (Approval Issued permits Uses)
open CanonicalRequest (Bytes)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {users : Directory} {s : Ledger.State n} {xs : List (Step p n)}
  {network : Bytes} {ρ : Resolution n} {book : List (Approval n)}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool} {m : Layout n}

variable {venue : Ticket → Venue n}

variable {fs : List AssetBinding.Function} {word : Ticket → List Site}
  {hub : Ticket → N3xIntent.Snapshot n}

def audit (table : List Rule) (fs : List AssetBinding.Function) (host : Bool) (cfg : Verification)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (word : Ticket → List Site)
    (venue : Ticket → Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (book : List (Approval n)) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (x : Receipt n) : Option Record :=
  let kept := select x.notices book
  if kept.all (AssetAlignment.review network users all ρ table fs word) &&
      kept.all (N3xIntent.review network users all ρ hub) then
    NativeSwapIntent.audit table host cfg network users all ρ venue book chain enc protect m x
  else none

theorem independent {other : List (Approval n)} {x y : Receipt n} {host : Bool} {cfg : Verification}
    (history : NativeFocus.minimize x = NativeFocus.minimize y)
    (approvals : select x.notices book = select y.notices other) :
    audit table fs host cfg network users ρ word venue hub book chain enc protect m x =
      audit table fs host cfg network users ρ word venue hub other chain enc protect m y := by
  rw [audit,audit,approvals,NativeSwapIntent.independent history approvals]

/-- The admission function comes from the actual invocation. The hub
    computes its plan independently of admission and runs it with that
    function on the actual opening ledger. -/
def admitting (d : N3xIntent.Snapshot n) (auth : Ledger.Admit n) :=
  {d with ctx := {d.ctx with auth}}

theorem admit {d : N3xIntent.Snapshot n} {r : N3xIntent.Route}
    {t : Ticket} {i : N3xExecution.Projection.Input n} {plan : N3xExecution.Projection.Plan n}
    (h : N3xIntent.Priced d r users ρ t i plan) (auth : Ledger.Admit n) :
    N3xIntent.Priced (admitting d auth) r users ρ t i plan := by
  refine ⟨h.signature,h.trader,h.fields,?_⟩
  cases i <;> exact h.prepared

def Position (table : List Rule) (fs : List AssetBinding.Function)
    (network : Bytes) (users : Directory) (ρ : Resolution n) (word : Ticket → List Site)
    (venue : Ticket → Venue n) (hub : Ticket → N3xIntent.Snapshot n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (pre : List LedgerEvent)
    (e : LedgerEvent) (post : List LedgerEvent) : Prop :=
  ∃ a x b first o last final k req, ∃ (approval : Approval n),
    xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
    Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
    AssetAlignment.Located table fs ρ word approval.ticket first o last ∧
    (∃ r ∈ table, r.entry = x.inv.entry ∧ AssetPath.Runs x.inv.entry.name r.body (word approval.ticket) ∧
      ∀ u ∈ table, u.entry.name = x.inv.entry.name → u = r) ∧ m.event o = e ∧
    pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations a)) ++
      first.map m.event ∧
    post.filter relevant = last.map m.event ++
      NativeScale.events m (AssetHistory.journal final (invocations b)) ∧
    x.tag = some (k,req) ∧ SpendAudit.Origin k a req ∧
    Issued network users all ρ book k req.val x.inv.ops approval ∧
    approval.ticket.signature.root = x.inv.entry.name ∧
    (∀ j, ¬ SignerTimeline.Before (MultiSigner.events xs) j (.key k)) ∧
    (∀ r : Route, x.inv.entry.name = r.name →
      ∃ q, Priced (venue approval.ticket) r users ρ approval.ticket q ∧
        instructions (venue approval.ticket) r q = x.inv.ops ∧
        Settlement (venue approval.ticket) r q (MultiSigner.ledger s a) final) ∧
    ∀ r : N3xIntent.Route, x.inv.entry.name = r.name →
      let d := admitting (hub approval.ticket) x.inv.auth
      ∃ i plan, N3xIntent.Priced d r users ρ approval.ticket i plan ∧ plan.ops = x.inv.ops ∧
        N3xIntent.Settlement d i plan (MultiSigner.ledger s a) final

theorem position {pre post : List LedgerEvent} {e : LedgerEvent}
    (unique : AssetRuleIdentity.Unique table) (cert : AssetBinding.Complete table all fs)
    (aligned : book.all (AssetAlignment.review network users all ρ table fs word) = true)
    (priced : book.all (N3xIntent.review network users all ρ hub) = true)
    (h : NativeSwapIntent.Position table all network users ρ venue book s xs m pre e post) :
    Position table fs network users ρ word venue hub book s xs m pre e post := by
  obtain ⟨a,x,b,first,o,last,final,k,req,approval,split,seq,ran,site,here,before,after,tag,
    origin,issued,name,hidden,swaps⟩ := h
  have loc := AssetAlignment.locate cert aligned issued seq
  refine ⟨a,x,b,first,o,last,final,k,req,approval,split,seq,ran,loc,unique.path site name loc,
    here,before,after,tag,origin,issued,name,hidden,swaps,?_⟩
  intro r eq
  obtain ⟨i,plan,quote,same⟩ := N3xIntent.checked priced issued (name.trans eq)
  have offer := admit quote x.inv.auth
  exact ⟨i,plan,offer,same,offer.settled (by rw [same]; exact ran)⟩


def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (venue : Ticket → Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (book : List (Approval n)) (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16)
    (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (z : Store) (out : Record),
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    audit table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word venue hub book chain enc protect m
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    inspect table out = true ∧ rows out.groups = segments rs ∧
    reconstruct w.numeric.ledger out = .ok z.numeric.ledger ∧
    ∀ pre e post, trace (rows out.groups) = pre ++ e :: post → relevant e = true →
      NativePhysical.Located w cs rs z pre e post ∧
      NativeIntent.Linked entries table all network users ρ
        (select (NativeInput.capture s (inputs xs)) book) s xs chain enc protect m pre e post ∧
      Position table fs network users ρ word venue hub
        (select (NativeInput.capture s (inputs xs)) book) s xs m pre e post

theorem verified (approved : AssetAccess.approved entries)
    (cert : Certified entries table) (abi : Complete entries all)
    (bindings : AssetBinding.Complete table all fs) (unique : AssetRuleIdentity.Unique table) :
    Checked entries table fs := by
  intro n p network users ρ word venue hub book s xs chain enc protect m w cs rs z out
    codec start safe budget exec made
  dsimp only [audit] at made
  split at made
  · rename_i ok
    obtain ⟨check,same,storage,each⟩ := NativeSwapIntent.verified approved cert abi network users ρ
      venue book s xs chain enc protect m w cs rs z out codec start safe budget exec made
    obtain ⟨aligned,priced⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨check,same,storage,?_⟩
    intro pre e post cut hit
    obtain ⟨loc,linked,swap⟩ := each pre e post cut hit
    exact ⟨loc,linked,position unique bindings aligned priced swap⟩
  · contradiction

end SoraSwap.NativeReview
