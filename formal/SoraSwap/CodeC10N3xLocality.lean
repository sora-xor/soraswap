/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LedgerLocality
import SoraSwap.CodeC10N3xAmountsRead

/-!
Relate two compiled N3x journals with different opening ledgers and
authority implementations. Only the fields needed by the plans and
policy checks must agree. Rejections are included in the observation.
-/
namespace SoraSwap.CodeC10N3xLocality
open LedgerLocality (View Agree Reads Covers Grants)
open N3xLedger (Hub move send)
open N3xExecution.Projection
open CodeC10N3xJournal (Attempt Snapshot Result run applyCall update)
open CodeC10N3xCaller (Certified)
open CodeC10Policy (Loaded)
open CodeQuoteEval (Scales)
open CodeC10N3xDisclosure (packet approve Safe)
open CodeC10Privacy (stream)
open CodePublicFrame (Names)

variable {n : Nat} {v : View n} {c : Config n} {h : Hub n} {a b : Attempt n}
  {book : Book} {op : Ledger.Op n} {plan : Plan n} {s t : Snapshot n}
  {xs ys : List (Attempt n)} {sc sc' : Nat → Option Nat} {x : Loaded}

def funds (h : Hub n) (v : View n) (account : Fin n) :=
  v.balance h.a account ∧ v.balance h.b account ∧ v.balance h.c account

structure Visible (h : Hub n) (v : View n) : Prop where
  policy : v.policy h.a ∧ v.policy h.b ∧ v.policy h.c
  token : v.policy h.token ∧ v.supply h.token
  reserves : funds h v h.vault

def debits (h : Hub n) (v : View n) (a : Attempt n) :=
  match a.input with
  | .deposit .. => funds h v a.ctx.actor
  | .burn .. => v.balance h.token a.ctx.actor
  | .claimFees .. | .tolerance .. => True

structure SameRequest (c : Config n) (v : View n) (a b : Attempt n) : Prop where
  request : a.input = b.input
  actor : a.ctx.actor = b.ctx.actor
  start : a.ctx.initialized = b.ctx.initialized
  access : a.ctx.assetOps = b.ctx.assetOps
  scales : scales c.hub a.ctx = scales c.hub b.ctx
  charges : debits c.hub v a
  grants : ∀ book plan, prepare c a.ctx book a.input = some plan →
    ∀ op ∈ plan.ops, Grants v a.ctx.auth b.ctx.auth op

structure Opening (v : View n) (s t : Snapshot n) : Prop where
  book : s.book = t.book
  paid : s.paid = t.paid
  ledger : Agree v s.ledger t.ledger

structure SameOutcome (v : View n) (s t : Result n) : Prop where
  replies : s.accepted = t.accepted
  writes : s.ops = t.ops
  closing : Opening v s.final t.final

theorem payment {src dst : Fin n} {coin q : Nat} (policy : v.policy coin)
    (balance : v.balance coin src) (mem : op ∈ move coin src dst q) : Reads v op := by
  unfold move at mem
  split at mem <;> simp at mem
  subst op
  exact ⟨policy,balance⟩

theorem payments {src dst : Fin n} {x y z : Nat} (vis : Visible h v)
    (can : funds h v src) (mem : op ∈ send h src dst x y z) : Reads v op := by
  simp only [send,List.mem_append] at mem
  rcases mem with (one|two)|three
  · exact payment vis.policy.1 can.1 one
  · exact payment vis.policy.2.1 can.2.1 two
  · exact payment vis.policy.2.2 can.2.2 three

theorem reads (vis : Visible c.hub v) (charge : debits c.hub v a)
    (ok : prepare c a.ctx book a.input = some plan) (mem : op ∈ plan.ops) : Reads v op := by
  unfold debits at charge
  cases inp : a.input <;> rw [inp] at ok charge <;> simp only [prepare] at ok <;>
    split at ok <;> first | contradiction | cases ok
  · simp only [depositPlan,List.mem_append,List.mem_singleton] at mem
    rcases mem with transfer|rfl
    · exact payments vis charge transfer
    · exact ⟨vis.token.1,trivial⟩
  · simp only [burnPlan,List.mem_append,List.mem_singleton] at mem
    rcases mem with rfl|transfer
    · exact ⟨vis.token.1,charge,vis.token.2⟩
    · exact payments vis vis.reserves transfer
  · exact payments vis vis.reserves mem
  · contradiction

theorem prepared (same : SameRequest c v a b) (book : Book) :
    prepare c a.ctx book a.input = prepare c b.ctx book b.input := by
  rw [← same.request]
  cases a.input <;> simp +instances only [prepare,quoteRedeem,quoteAssets,quoteMint,same.actor,same.start,
    same.access,same.scales] <;> congr

def Correspond (v : View n) : Option (Plan n × Ledger.State n) →
    Option (Plan n × Ledger.State n) → Prop
  | none,none => True
  | some (p,l),some (q,m) => p = q ∧ Agree v l m
  | _,_ => False

theorem call (ok : Certified x) (left : Scales c sc) (right : Scales c sc')
    (vis : Visible c.hub v) (opening : Opening v s t) (same : SameRequest c v a b) :
    Correspond v (applyCall x.file c sc s a) (applyCall x.file c sc' t b) := by
  unfold applyCall
  rw [CodeC10N3xBatch.agrees ok.ready left,CodeC10N3xBatch.agrees ok.ready right]
  unfold execute
  rw [← opening.book,← prepared same]
  cases prep : prepare c a.ctx s.book a.input with
  | none => exact True.intro
  | some p =>
    have covers : Covers v a.ctx.auth b.ctx.auth p.ops := by
      intro op mem
      exact ⟨reads vis same.charges prep mem,same.grants _ _ prep op mem⟩
    have trace := LedgerLocality.batch opening.ledger covers
    change Correspond v ((Ledger.run a.ctx.auth s.ledger p.ops).bind fun m => some (p,m))
      ((Ledger.run b.ctx.auth t.ledger p.ops).bind fun m => some (p,m))
    cases l : Ledger.run a.ctx.auth s.ledger p.ops <;>
      cases m : Ledger.run b.ctx.auth t.ledger p.ops <;> rw [l,m] at trace
    · exact True.intro
    · exact False.elim trace
    · exact False.elim trace
    · exact ⟨rfl,trace⟩

inductive Parallel (c : Config n) (v : View n) : List (Attempt n) → List (Attempt n) → Prop
  | nil : Parallel c v [] []
  | cons {i j : Attempt n} {rest more : List (Attempt n)} :
      SameRequest c v i j → Parallel c v rest more → Parallel c v (i :: rest) (j :: more)

theorem history (ok : Certified x) (left : Scales c sc) (right : Scales c sc')
    (vis : Visible c.hub v) (opening : Opening v s t)
    (requests : Parallel c v xs ys) :
    SameOutcome v (run x.file c sc s xs) (run x.file c sc' t ys) := by
  induction requests generalizing s t with
  | nil => exact ⟨rfl,rfl,opening⟩
  | @cons a b rest more same _ ih =>
    have paired := call ok left right vis opening same
    rw [run,run]
    cases l : applyCall x.file c sc s a <;> cases r : applyCall x.file c sc' t b <;>
      rw [l,r] at paired
    · have later := ih opening
      exact ⟨congrArg (false :: ·) later.replies,later.writes,later.closing⟩
    · exact False.elim paired
    · exact False.elim paired
    · rename_i x1 x2
      obtain ⟨p,i⟩ := x1
      obtain ⟨q,j⟩ := x2
      obtain ⟨rfl,states⟩ := paired
      have later := ih (s := update s a p i) (t := update t b p j)
        ⟨rfl,by simp [update,opening.paid,same.request],states⟩
      exact ⟨congrArg (true :: ·) later.replies,congrArg (p.ops ++ ·) later.writes,later.closing⟩

open SignerTimeline (Population Event)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open CodeC10N3xDisclosure (Pair History combine protectedPrefix)
open CodeC10Privacy (Packet)

structure Protection where
  codec : Codecs
  keys : Credentials
  population : Population
  events : List (Event population)
  idle : List Nat
  texts : List String

def Protection.checked (d : Protection) (ps : List Packet) :=
  approve d.codec d.keys d.events d.idle d.texts ps = true

def Protection.safe (d : Protection) (raw : SigningFiles.Bytes) :=
  Safe d.codec d.events d.idle d.texts raw

def log (names : Names n) (scope : String) (out : Result n) :=
  out.ops.map (packet names scope)

/-- The two signer populations and private strings can differ. Each
scanner has to accept its own publication. Opening balances outside the
agreed view cannot change the commit bits or the observed packet bytes. -/
theorem privacy (ok : Certified x) (left : Scales c sc) (right : Scales c sc')
    (vis : Visible c.hub v) (opening : Opening v s t) (requests : Parallel c v xs ys)
    {names : Names n} {scope : String} {d d' : Protection}
    (approved : d.checked (log names scope (run x.file c sc s xs)))
    (second : d'.checked (log names scope (run x.file c sc' t ys))) :
    let one := run x.file c sc s xs
    let two := run x.file c sc' t ys
    let first := log names scope one
    let other := log names scope two
    SameOutcome v one two ∧ first = other ∧
    (∃ recs recs' : List (Option Pair), History x first recs ∧ History x other recs' ∧
      recs.mapM combine = some first ∧ recs'.mapM combine = some first) ∧
    ∀ ch, stream ch first = stream ch other ∧
      ∀ raw, List.IsPrefix raw (stream ch first) → d.safe raw ∧ d'.safe raw := by
  have same := history ok left right vis opening requests
  have eq : log names scope (run x.file c sc s xs) = log names scope (run x.file c sc' t ys) :=
    congrArg (List.map (packet names scope)) same.writes
  obtain ⟨r,h,seen⟩ := CodeC10N3xJournal.recorded (s := s) (xs := xs) ok left names scope
  obtain ⟨r',h',seen'⟩ := CodeC10N3xJournal.recorded (s := t) (xs := ys) ok right names scope
  refine ⟨same,eq,⟨r,r',h,h',seen,seen'.trans (congrArg some eq.symm)⟩,
    fun ch => ⟨congrArg (stream ch) eq,fun raw cut => ?_⟩⟩
  rw [← eq] at second
  exact ⟨protectedPrefix approved ch cut,protectedPrefix second ch cut⟩

end SoraSwap.CodeC10N3xLocality
