/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketSafety
import SoraSwap.N3xAuditResults

/-!
Replay each committed, nonempty N3x batch under one checked image, hub
and approval policy. The posting determines the exact ledger prefix and
live admission function. The continuity scan supplies the opening book.
The next call may use a different actor, permissions and scratch memory.
-/
namespace SoraSwap.CodeBasketHistory
open CodePolicy (Loaded)
open CodeQuoteEval (Scales Table)
open CodeBasketEval (run expected method)
open CodeBasketSafety (memory applyWrites commit)
open N3xExecution.Projection (Config Context Book Plan Input)
open N3xContinuity (Hub Cursor Valid Applied step)
open N3xIntent (Route)
open PostedHistory (Policy posted batch scan)
open MultiSigner (Call Step ledger)
open AssetPermit (Approval)
open SignerTimeline (Population Before)

variable {n : Nat} {x : Loaded} {d : Policy n} {h : Hub n} {u v z : Cursor}
  {s t : Ledger.State n} {y : Call n} {route : Route} {a : Approval n}
  {i : Input n} {plan : Plan n} {sc : Nat → Option Nat}

/-- Authority is an invocation input at index zero. The initialization
    flag also comes from the context. All other declared fields come from
    the fixed configuration or current book. -/
theorem persistent (c : Config n) (s : Book) (a b : Context n) (sc tc : Nat → Option Nat)
    (left right : Table) (init : a.initialized = b.initialized)
    {key tag : Nat} (field : CodeBasketFields.schema key = some tag) :
    memory c a s sc left key = memory c b s tc right key := by
  obtain ⟨p,mem,rfl,_⟩ := CodeBasketFields.schema_iff.mp field
  simp [CodeBasketFields.fields,CodeBasketFields.extra,CodeQuoteLiterals.fields] at mem
  repeat' first | rcases mem with old | mem; subst p; first | rfl | exact congrArg CodeQuoteEval.flag init
                | subst p; rfl

/-- The pricing witness uses the signed argument fields. Execution uses
    the admission function that actually produced this ledger transition. -/
structure Replay (x : Loaded) (h : Hub n) (u v : Cursor) (y : Call n)
    (s t : Ledger.State n) (a : Approval n) (i : Input n) (plan : Plan n) : Prop where
  entry : y.inv.entry.name = x.file.owner ++ "." ++ (method i).name
  root : ((method i).name,4 * (method i).pc) ∈ CodeHeader.entries (CodeImage.header x.file)
  ordered : (expected i plan).ops = y.inv.ops
  executed : ∀ sc, Scales h.config sc → ∀ scratch depth,
    run x.file h.config (h.live a.ticket u y.inv.auth).ctx u.book s sc scratch depth i =
      some (expected i plan,t)
  committed : ∀ sc, Scales h.config sc → ∀ scratch depth,
    let ctx := (h.live a.ticket u y.inv.auth).ctx
    commit x h.config ctx u.book s sc scratch depth i =
      (memory h.config ctx v.book sc scratch,t)
  handoff : ∀ sc scratch (next : Context n) tc fresh key tag,
    next.initialized = true → CodeBasketFields.schema key = some tag →
    applyWrites (memory h.config (h.live a.ticket u y.inv.auth).ctx u.book sc scratch)
      (expected i plan) key = memory h.config next v.book tc fresh key

theorem replay (ok : CodeBasketTable.Checked x)
    (app : Applied d h u v y s t route a i plan) (name : y.inv.entry.name = route.name) :
    Replay x h u v y s t a i plan := by
  have ran : ∀ sc, Scales h.config sc → ∀ scratch depth,
      run x.file h.config (h.live a.ticket u y.inv.auth).ctx u.book s sc scratch depth i =
        some (expected i plan,t) := by
    intro sc precision scratch depth
    rw [CodeBasketSafety.execution ok precision]
    exact congrArg (Option.map (fun r : Plan n × Ledger.State n => (expected i r.1,r.2)))
      app.settlement.executed
  have ready : N3xExecution.Projection.prepare h.config (h.live a.ticket u y.inv.auth).ctx
      u.book i = some plan := app.priced.prepared
  refine ⟨?_,(ok.fields.entry (method i)).1,app.ordered,ran,?_,?_⟩
  · rw [name,ok.hub]
    have args := app.priced.fields
    cases route <;> cases i <;> first | rfl | contradiction
  · intro sc precision scratch depth
    simp only [commit,ran sc precision,CodeBasketSafety.stored sc scratch ready,
      app.closing]
  · intro sc scratch next tc fresh key tag init field
    rw [CodeBasketSafety.stored sc scratch ready,app.closing]
    exact persistent _ _ _ _ _ _ _ _ (app.settlement.authorized.2.trans init.symm) field

theorem applied (ok : CodeBasketTable.Checked x)
    (one : step d h u (batch y) = some v)
    (ran : Ledger.run y.inv.auth s y.inv.ops = some t)
    (name : y.inv.entry.name = route.name) :
    ∃ a i plan req, Applied d h u v y s t route a i plan ∧
      y.tag = some (a.ticket.key,req) ∧
      N3xCash.Cash d h u y s t (a.ticket.key,req.val.body) (h.context a.ticket).actor i ∧
      Replay x h u v y s t a i plan := by
  obtain ⟨a,i,plan,req,app,tag,cash⟩ := N3xCash.checked one ran name
  exact ⟨a,i,plan,req,app,tag,cash,replay ok app name⟩

variable {p : Population} {xs l r : List (Step p n)} {allow : EffectAudit.Permits n}

/-- Both audits identify the very same credential and request. The
    public method, signed input, program output and ledger transition
    are tied to this position, even if the same amount is paid twice. -/
structure Payment (x : Loaded) (d : Policy n) (h : Hub n) (u v : Cursor) (y : Call n)
    (s t : Ledger.State n) (route : Route) (a : Approval n) (i : Input n) (plan : Plan n)
    (req : CanonicalRequest.Accepted) (allow : EffectAudit.Permits n)
    (xs l : List (Step p n)) : Prop where
  source : Applied d h u v y s t route a i plan
  tag : y.tag = some (a.ticket.key,req)
  cash : N3xCash.Cash d h u y s t (a.ticket.key,req.val.body) (h.context a.ticket).actor i
  replayed : Replay x h u v y s t a i plan
  permitted : allow a.ticket.key req.val = some (expected i plan).ops
  origin : SpendAudit.Origin a.ticket.key l req
  protectedKey : ∀ j, ¬Before (MultiSigner.events xs) j (.key a.ticket.key)

theorem payment (image : CodeBasketTable.Checked x)
    (one : step d h u (batch y) = some v) (audit : EffectAudit.accept d.users s xs allow = true)
    (split : xs = l ++ .invoke y :: r)
    (ran : Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t)
    (active : y.inv.ops ≠ []) (name : y.inv.entry.name = route.name) :
    ∃ a i plan req, Payment x d h u v y (ledger s l) t route a i plan req allow xs l := by
  obtain ⟨a,i,plan,req,app,tag,cash,code⟩ := applied image one ran name
  obtain ⟨k,msg,seen,permit,origin,protectedKey⟩ := EffectAudit.atCall audit split ran active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (seen.symm.trans tag))
  exact ⟨a,i,plan,_,app,tag,cash,code,by rw [code.ordered,permit],origin,protectedKey⟩

/-- One policy, checked image and opening state for the entire history.
    Other entries may run under the isolation condition of the scan.
    Empty and reverted batches are absent from the posted sequence. -/
structure Checked (x : Loaded) (d : Policy n) (h : Hub n) (u : Cursor)
    (s : Ledger.State n) (xs : List (Step p n)) (z : Cursor)
    (allow : EffectAudit.Permits n) : Prop where
  image : CodeBasketTable.Checked x
  scales : ∃ sc, Scales h.config sc
  continuity : N3xContinuity.Checked d h u s xs z
  every : ∀ l r, xs = l ++ r →
    ∃ v, scan (step d h) u (posted s l) = some v ∧ Valid h v (ledger s l) ∧
      v.paid = u.paid + ((posted s l).map (N3xContinuity.fee h)).sum ∧
      ∀ w, w ≠ h.config.hub.vault → ∀ coin, N3xAudit.Bounds d h s w coin l
  each : ∀ l y r t, xs = l ++ .invoke y :: r →
    Ledger.run y.inv.auth (ledger s l) y.inv.ops = some t → y.inv.ops ≠ [] →
    ∀ route : Route, y.inv.entry.name = route.name →
    ∃ before after a i plan req, scan (step d h) u (posted s l) = some before ∧
      step d h before (batch y) = some after ∧ scan (step d h) after (posted t r) = some z ∧
      Valid h before (ledger s l) ∧ Valid h after t ∧
      Payment x d h before after y (ledger s l) t route a i plan req allow xs l
  distinct : ∀ front middle back y w,
    EffectAudit.batches s (SignerAudit.inputs xs) = front ++ y :: middle ++ w :: back →
    EffectAudit.message p.sha y ≠ EffectAudit.message p.sha w

theorem verified (image : CodeBasketTable.Checked x) (precision : Scales h.config sc)
    (initial : Valid h u s) (ok : scan (step d h) u (posted s xs) = some z)
    (audit : EffectAudit.accept d.users s xs allow = true) :
    Checked x d h u s xs z allow := by
  have history := N3xContinuity.verified initial ok
  refine ⟨image,⟨sc,precision⟩,history,fun _ _ split => N3xAudit.every initial ok audit split,?_,
    fun _ _ _ _ _ split => EffectAudit.distinct audit split⟩
  intro l y r t split ran active route name
  obtain ⟨before,after,_,_,_,first,one,last,start,finish,_⟩ :=
    history.each l y r t split ran active route name
  obtain ⟨a,i,plan,req,settled⟩ := payment image one audit split ran active name
  exact ⟨before,after,a,i,plan,req,first,one,last,start,finish,settled⟩

open N3xAuditExamples (policy history invoke)
open N3xContinuityExamples (hub start paid)
open N3xIntentExamples (cfg ctx opening units mintedPlan burnedPlan mintedLedger burnedLedger paidLedger)

def whole (_ : Ledger.Asset) : Option Nat := some 0

/-- The existing synthetic three-request history, using whole-unit
    precision. Mint 36, redeem 35 and pay the five accrued units to
    account two. The burn and claim both spend the full available amount. -/
theorem exampleHistory (image : CodeBasketTable.Checked x) :
    Checked x policy hub start opening history paid (WriterAudit.permits policy) ∧
    RequestBook.remaining history
      (PostedBook.used N3xAudit.selected (posted opening history)) = [] ∧
    ledger opening history = paidLedger ∧
    ∀ scratch depth,
      run x.file cfg ctx start.book opening whole scratch depth
          (.deposit (units 10) (units 10) (units 20)) =
        some (⟨[(27,units 9),(28,units 9),(29,units 18),(30,units 1),(31,units 1),(32,units 2),
          (2,units 36),(47,units 4)],(invoke .deposit).inv.ops,units 36⟩,mintedLedger) ∧
      run x.file cfg ctx mintedPlan.book mintedLedger whole scratch depth (.burn (units 36)) =
        some (⟨[(27,0),(28,0),(29,0),(30,units 1),(31,units 1),(32,units 3),
          (33,units 1),(2,0)],(invoke .burn).inv.ops,units 35⟩,burnedLedger) ∧
      run x.file cfg ctx burnedPlan.book burnedLedger whole scratch depth (.claimFees 2) =
        some (⟨[(30,0),(31,0),(32,0)],(invoke .claim).inv.ops,units 5⟩,paidLedger) := by
  have precision : Scales cfg whole := by constructor <;> rfl
  refine ⟨verified image (sc := whole) precision N3xAuditExamples.initial
    N3xAuditExamples.replay N3xAuditExamples.ok,N3xAuditResults.consumed.2,rfl,?_⟩
  intro scratch depth
  simp only [CodeBasketSafety.execution image precision]
  exact ⟨rfl,rfl,rfl⟩

end SoraSwap.CodeBasketHistory
