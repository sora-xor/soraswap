/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSharedWallet
import SoraSwap.SharedSeries
import SoraSwap.SharedStream

/-!
Check a sequence of private interval packets with one protected wallet.
An interval supplies its own approved requests, resolutions, product
snapshot and control settings. The account mapping, amount per request,
protected balance and verification directory are fixed for the series.
-/
namespace SoraSwap.NativeSeries

open NativeScale (Layout Matches)
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification capture verifier)
open NativeShared (Limit constrained)
open NativeSharedWallet (screen)
open NativeFinite (Defaults paths path limited)
open NativeContinuity (Window payments)
open NativeOwnerRules (Encoding)
open NativeCompact (Record)
open NativeProgram (Store Call)
open NativeDirect (Row)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open SharedSeries (Wallet)
open SignerAudit (inputs Input)
open SignerTimeline (Population)
open MultiSigner (Step Directory invocations ledger)
open CanonicalRequest (Request Bytes)
open Iroha (AccountId)

structure Settings (n : Nat) where
  chain : UInt16
  encoding : Encoding
  protect : AccountId → Bool
  layout : Layout n
  wallet : Wallet n
  venue : Ticket → SwapIntent.Venue n
  hub : Ticket → N3xIntent.Snapshot n
  pad : Defaults

structure Scope (n : Nat) where
  network : Bytes
  users : Directory
  resolve : Resolution n
  word : Ticket → List Site
  window : Window n
  approvals : List (Approval n)
  requests : List Request

/-- Only the summary is needed for cross-interval signature checks.
    All private material is local to the verifier. -/
structure Packet (n : Nat) where
  host : Bool
  network : Bytes
  resolve : Resolution n
  sites : List (Ticket × List Site)
  window : Window n
  requests : List Request
  summary : SharedStream.Summary
  localData : Option (NativeFinite.Packet n)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {cfg : Verification} {d : Settings n}
  {scope : Scope n} {x : Receipt n} {host : Bool} {out : Record}

def Settings.policy (d : Settings n) (book : List Request) : Limit n :=
  ⟨d.wallet.key,d.wallet.asset,d.wallet.account,book,d.wallet.amount⟩

def digest (cfg : Verification) (ns : List (Notice n)) :=
  SharedStream.summary cfg.verification cfg.sha (ns.map Notice.timing) (payments ns)

theorem observations (s : Ledger.State n) (ys : List (Input n)) :
    ((NativeInput.capture s ys).map Notice.timing).filter SharedStream.observed =
      ys.filter SharedStream.observed := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | exposure | release =>
      simp only [NativeInput.capture,List.map_cons,Notice.timing,List.filter_cons,ih]
    | invoke c =>
      rw [NativeInput.capture]
      cases Ledger.run c.inv.auth s c.inv.ops <;>
        simp [Notice.timing,SharedStream.observed,ih]

theorem actual (s : Ledger.State n) (xs : List (Step p n)) :
    digest (verifier p) (NativeInput.capture s (inputs xs)) = SharedStream.actual s xs := by
  rw [digest,NativeContinuity.actual]
  exact SharedStream.congruent _ _ (observations ..)

def pack (cfg : Verification) (d : Settings n) (scope : Scope n) (host : Bool) (x : Receipt n) :
    Packet n :=
  let kept := NativeIntentFocus.select x.notices scope.approvals
  ⟨host,scope.network,scope.resolve,paths kept scope.word,limited d.venue d.hub scope.window,
    scope.requests,digest cfg x.notices,NativeShared.reduce cfg scope.users scope.approvals x⟩

def review (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n) (packet : Packet n) :=
  NativeSharedWallet.review table fs packet.host packet.network packet.resolve (path packet.sites)
    packet.window d.chain d.encoding d.protect d.layout d.venue d.hub d.pad (d.policy packet.requests)
    [] packet.localData

def approved (table : List Rule) (fs : List AssetBinding.Function) (cfg : Verification)
    (d : Settings n) (scope : Scope n) (host : Bool) (x : Receipt n) (out : Record) :=
  screen d.encoding d.protect d.layout (d.policy scope.requests)
      (NativeFinite.reduce cfg scope.users scope.approvals x) = true ∧
  constrained table fs host cfg scope.network scope.users scope.resolve scope.word scope.window
    scope.approvals d.chain d.encoding d.protect d.layout [d.policy scope.requests] x = some out

theorem review_iff (codec : ∀ i, cfg.fields i = BodyCodec.decode) :
    review table fs d (pack cfg d scope host x) = some out ↔
      approved table fs cfg d scope host x out := by
  dsimp only [review,pack]
  rw [NativeSharedWallet.review_iff codec]
  have same : ∀ a ∈ NativeIntentFocus.select x.notices scope.approvals,
      path (paths (NativeIntentFocus.select x.notices scope.approvals) scope.word) a.ticket =
        scope.word a.ticket := by
    intro a mem
    have hit : a.ticket ∈ (NativeIntentFocus.select x.notices scope.approvals).map Approval.ticket :=
      List.mem_map.mpr ⟨a,mem,rfl⟩
    simp only [path,paths,NativeReadSet.lookup,ite_eq_left hit,Option.getD_some]
  unfold approved constrained NativeShared.audit
  rw [NativeFinite.reduced same]

def collect (ps : List (Packet n)) := SharedStream.combine (ps.map Packet.summary)

def capacity (d : Settings n) (ps : List (Packet n)) :=
  SharedBudget.cap (ps.flatMap Packet.requests) d.wallet.amount

def audit (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) : Option (List Record) :=
  if SharedStream.check (collect ps) && decide (capacity d ps ≤ maximum) then
    ps.mapM (review table fs d)
  else none

/-- Private evidence used to relate the inputs to execution. The store
    following one interval is the opening store of the next. -/
structure Block (p : Population) (n : Nat) where
  scope : Scope n
  steps : List (Step p n)
  calls : List Call
  rows : List Row
  closing : Store

def Block.internal (b : Block p n) (table : List Rule) (s : Ledger.State n) :=
  AssetPath.internal table s (invocations b.steps)

def Block.receipt (b : Block p n) (d : Settings n) (s : Ledger.State n) (w : Store) :=
  capture s (inputs b.steps) d.protect w.numeric.ledger b.rows b.calls

def Block.packet (b : Block p n) (table : List Rule) (d : Settings n) (s : Ledger.State n) (w : Store) :=
  pack (verifier p) d b.scope (b.internal table s) (b.receipt d s w)

def packets (table : List Rule) (d : Settings n) (s : Ledger.State n) (w : Store) :
    List (Block p n) → List (Packet n)
  | [] => []
  | b :: bs => b.packet table d s w :: packets table d (ledger s b.steps) b.closing bs

def steps (bs : List (Block p n)) := bs.flatMap Block.steps
def requests (bs : List (Block p n)) := bs.flatMap fun b => b.scope.requests

theorem collected (table : List Rule) (d : Settings n) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) :
    collect (packets table d s w bs) = SharedStream.actual s (steps bs) := by
  induction bs generalizing s w with
  | nil => rfl
  | cons b bs ih =>
    change collect (b.packet table d s w :: _) = SharedStream.actual s (b.steps ++ steps bs)
    rw [SharedStream.actual_append,← ih (ledger s b.steps) b.closing]
    simp only [collect,List.map_cons,SharedStream.combine_right,List.foldr_cons]
    exact congrArg (fun a => SharedStream.merge a _) (actual s b.steps)

theorem request_list (table : List Rule) (d : Settings n) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) :
    (packets table d s w bs).flatMap Packet.requests = requests bs := by
  induction bs generalizing s w with
  | nil => rfl
  | cons b bs ih =>
    rw [packets,List.flatMap_cons,ih]
    rfl

theorem allowances (table : List Rule) (d : Settings n) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) :
    capacity d (packets table d s w bs) = SharedBudget.cap (requests bs) d.wallet.amount := by
  rw [capacity,request_list]

theorem audit_iff {s : Ledger.State n} {w : Store} {bs : List (Block p n)}
    {os : List Record} {maximum : Nat} :
    audit table fs d maximum (packets table d s w bs) = some os ↔
    SharedCheck.accepted s (steps bs) = true ∧
    SharedBudget.cap (requests bs) d.wallet.amount ≤ maximum ∧
    (packets table d s w bs).mapM (review table fs d) = some os := by
  rw [audit,collected,SharedStream.correct,allowances]
  split <;> simp_all only [Bool.and_eq_true,decide_eq_true_eq,reduceCtorEq] <;> grind

theorem review_eq (codec : ∀ i, cfg.fields i = BodyCodec.decode) :
    review table fs d (pack cfg d scope host x) = some out ↔
      NativeSharedWallet.review table fs host scope.network scope.resolve scope.word scope.window
        d.chain d.encoding d.protect d.layout d.venue d.hub d.pad (d.policy scope.requests) []
        (NativeShared.reduce cfg scope.users scope.approvals x) = some out := by
  rw [review_iff codec,NativeSharedWallet.review_iff codec]
  rfl

structure Ready (d : Settings n) (s : Ledger.State n) (w : Store) (b : Block p n) : Prop where
  initial : b.scope.window.initial s
  budget : LedgerScale.Budget d.layout.scale s (ScaleHistory.planned (invocations b.steps))
  execution : NativeRestart.Chain w b.calls b.rows b.closing

inductive Runs (d : Settings n) : Ledger.State n → Store → List (Block p n) → Store → Prop where
  | nil (s w) : Runs d s w [] w
  | cons {s w b bs z} (one : Ready d s w b)
      (tail : Runs d (ledger s b.steps) b.closing bs z) : Runs d s w (b :: bs) z

end SoraSwap.NativeSeries
