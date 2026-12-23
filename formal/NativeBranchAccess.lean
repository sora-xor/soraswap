/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchProof
import NativeStatementTicket

/-! A server chooses an immutable interval, the enrolled wallets and
one-use challenges. A ticket authorizes only the aggregate for its
scoped balance. Neither a cut nor a grouping is a reader parameter. -/
namespace SoraSwap.NativeBranchAccess
open NativeStatementTicket (Base Ticket describe Approved spent)
open NativeWalletSelection (select selected)
open NativePortfolio (Plan key)
open NativeSeries (Settings)
open NativePhysicalTrace (relevant)
open NativeBranchStream (log)
open NativeCompact (Record)
open NativeProgram (Store)
open NativeContinuity (Window)
open NativeShared (Limit)
open PostedHistory (Policy)
open SourceBatch (Inputs)
open SourceReplay (requests)
open SiteCandidates (Context forget)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open StatementAuthority (Attempt Authorized)
open StatementPermit (run authorize authorize_iff)
open StateRoot (Word Bytes)
open SourceStatement (Statement actual)
open Iroha (LedgerEvent)

variable {n : Nat} {p : Population} {d : Policy n} {window : Window n} {env : Inputs n}
    {s : Ledger.State n} {xs : List (Step p n)} {w z : Store} {cfg : Settings n}
    {out : Record} {limits : List (Limit n)} {tape code : List Nat}
    {b : Base} {book : List Ticket} {used : List Word} {rs l tail : List Attempt}
    {r : Attempt} {plans : List (Plan n)} {v : Statement} {read : Ticket → Option Statement}

/-- The two readers share a ticket format. Give them distinct signed audiences. -/
structure Readers where
  totals : Word
  detail : Word
  apart : totals ≠ detail

theorem separate {a : Readers} {c : Base} (left : b.audience = a.totals)
    (right : c.audience = a.detail) (t u : Ticket) :
    StatementMessage.encode (describe b t) ≠ StatementMessage.encode (describe c u) := by
  intro same
  have eq := (NativeStatementTicket.injective same).1
  exact a.apart (left.symm.trans ((congrArg Base.audience eq).trans right))

def aggregate (cfg : Settings n) (plans : List (Plan n)) (e : Context n)
    (ks : List RequestBook.Ticket) (events : List LedgerEvent) (start : Iroha.Ledger)
    (t : Ticket) : Option Statement :=
  (select cfg plans t.target).bind fun a =>
    BranchBalances.statement cfg.layout.event e ks (events.filter relevant)
      a.wallet.account a.wallet.asset (start.amount t.target.balance)

def replies (b : Base) (book : List Ticket) (used : List Word)
    (rs : List Attempt) (read : Ticket → Option Statement) :=
  (run (describe b) book used rs).grants.map fun a => a.bind read

theorem position (split : rs = l ++ r :: tail) :
    (replies b book used rs read)[l.length]? =
      some ((authorize (describe b) book (spent b book used l) r).bind read) := by
  rw [replies,List.getElem?_map,StatementPermit.atAttempt split]; rfl

theorem refusal (split : rs = l ++ r :: tail)
    (denied : ∀ t ∈ book, ¬ Authorized (describe b t) r) :
    (replies b book used rs read)[l.length]? = some none := by
  rw [position split]
  cases h : authorize (describe b) book (spent b book used l) r with
  | none => rfl
  | some t =>
    have ok := authorize_iff.mp h
    exact (denied t ok.member ok.authorized).elim

theorem wrongReader {a : Readers} (left : b.audience = a.totals)
    (right : r.context.audience = a.detail) (split : rs = l ++ r :: tail) :
    (replies b book used rs read)[l.length]? = some none := by
  apply refusal split
  intro t _ ok
  exact a.apart (left.symm.trans (ok.audience.trans right))

/-- Equality on approved reads suffices for indistinguishable transcripts,
including for different private records or populations. -/
theorem privateReads {other : Ticket → Option Statement}
    (agree : ∀ l r tail t, rs = l ++ r :: tail → Approved b book used l r t →
      read t = other t) :
    replies b book used rs read = replies b book used rs other := by
  apply List.map_congr_left
  intro choice member
  cases choice with
  | none => rfl
  | some t =>
    obtain ⟨i,atI⟩ := List.mem_iff_getElem?.mp member
    have lt : i < rs.length := by
      rw [← StatementPermit.length (describe b) book used rs]
      exact (List.getElem?_eq_some_iff.mp atI).choose
    have split := List.take_append_drop i rs
    rw [List.drop_eq_getElem_cons lt] at split
    have eq : (rs.take i).length = i := List.length_take_of_le (Nat.le_of_lt lt)
    exact agree _ _ _ t split.symm ((StatementPermit.granted split.symm).mp (by rw [eq]; exact atI))

/-- Carry the spent list across restart, even if selection or recovery failed. -/
theorem replay {next : Base} {other : List Ticket} {q : Attempt} {t : Ticket}
    {before after : List Attempt} (split : rs = l ++ r :: tail)
    (ok : Approved b book used l r t) (same : q.request.nonce = r.request.nonce) :
    (replies next other (spent b book used rs) (before ++ q :: after) read)[before.length]? =
      some none := by
  have first := (StatementPermit.granted split).mpr ok
  rw [replies,List.getElem?_map,spent,StatementPermit.replay split first same]; rfl

def answer (s : Ledger.State n) (xs : List (Step p n)) (a : Plan n) : Statement :=
  ⟨actual s xs a.wallet.account a.wallet.asset,
    (ledger s xs).balance a.wallet.asset a.wallet.account⟩

theorem lookup (checked : NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code)
    (start : NativeScale.Matches cfg.layout s w.numeric.ledger) (t : Ticket) :
    aggregate cfg plans (forget env) (requests s xs) (log out) w.numeric.ledger t =
      (select cfg plans t.target).map (answer s xs) := by
  unfold aggregate
  cases pick : select cfg plans t.target with
  | none => rfl
  | some a =>
    have same := (selected pick).2.1
    rw [Option.bind_some,← same,key,start.balances]
    exact checked.certificate.statement _ _

def summary (s : Ledger.State n) (xs : List (Step p n)) (a : Plan n) :=
  (actual s xs a.wallet.account a.wallet.asset,s.balance a.wallet.asset a.wallet.account)

variable {k : Nat} {q : Population} {policy' : Policy k} {window' : Window k} {env' : Inputs k}
    {s' : Ledger.State k} {ys : List (Step q k)} {w' z' : Store} {cfg' : Settings k}
    {out' : Record} {limits' : List (Limit k)} {tape' code' : List Nat}

theorem disclosure (a : Plan n) (a' : Plan k) :
    answer s xs a = answer s' ys a' ↔ summary s xs a = summary s' ys a' := by
  simp only [answer,summary,Statement.mk.injEq,Prod.mk.injEq]
  have one := SourceStatement.equation s xs a.wallet.account a.wallet.asset
  have two := SourceStatement.equation s' ys a'.wallet.account a'.wallet.asset
  constructor
  · rintro ⟨same,close⟩
    rw [same,close] at one
    exact ⟨same,by omega⟩
  rintro ⟨same,start⟩
  rw [same,start] at one
  exact ⟨same,by omega⟩

/-- Exact observation for fixed authorization inputs. Both populations,
histories, native layouts and enrolled wallet lists may vary. Only a
granted ticket can reveal selection success and the three amounts. -/
theorem transcript (first : NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code)
    (second : NativeBranchProof.Result policy' window' env' s' ys cfg'.layout w' z' out' limits' tape' code')
    (one : NativeScale.Matches cfg.layout s w.numeric.ledger)
    (two : NativeScale.Matches cfg'.layout s' w'.numeric.ledger)
    (next : List (Plan k)) :
    replies b book used rs (aggregate cfg plans (forget env) (requests s xs) (log out) w.numeric.ledger) =
      replies b book used rs (aggregate cfg' next (forget env') (requests s' ys) (log out') w'.numeric.ledger) ↔
    ∀ l r tail t, rs = l ++ r :: tail → Approved b book used l r t →
      (select cfg plans t.target).map (summary s xs) = (select cfg' next t.target).map (summary s' ys) := by
  have eq (t : Ticket) :
      aggregate cfg plans (forget env) (requests s xs) (log out) w.numeric.ledger t =
        aggregate cfg' next (forget env') (requests s' ys) (log out') w'.numeric.ledger t ↔
      (select cfg plans t.target).map (summary s xs) = (select cfg' next t.target).map (summary s' ys) := by
    rw [lookup first one,lookup second two]
    cases select cfg plans t.target <;> cases select cfg' next t.target <;> simp [disclosure]
  constructor
  · intro same l r tail t split grant
    have observed := congrArg (fun xs => xs[l.length]?) same
    rw [position split,position split,authorize_iff.mpr grant,Option.some.injEq] at observed
    exact (eq t).mp observed
  intro agree
  exact privateReads fun l r tail t cut ok => (eq t).mpr (agree l r tail t cut ok)

def Valid (cfg : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (xs : List (Step p n)) (w z : Store) (b : Base) (book : List Ticket)
    (used : List Word) (rs l : List Attempt) (r : Attempt) (v : Statement) :=
  ∃ t a, Approved b book used l r t ∧ t ∈ book ∧
    Authorized (describe b t) r ∧ t.nonce ∈ spent b book used rs ∧
    select cfg plans t.target = some a ∧ a ∈ plans ∧ key cfg a = t.target.balance ∧
    a.wallet.key = t.target.publicKey ∧ cfg.protect t.target.balance.account = true ∧
    t.target.balance.account = NativeOwnerRules.owner cfg.encoding t.target.publicKey ∧
    (∀ c ∈ plans, key cfg c = t.target.balance → c = a) ∧
    v = answer s xs a ∧ v.closing = z.numeric.ledger.amount t.target.balance ∧
    v.closing + v.gross.paid = w.numeric.ledger.amount t.target.balance + v.gross.received

theorem released (checked : NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code)
    (start : NativeScale.Matches cfg.layout s w.numeric.ledger) (split : rs = l ++ r :: tail) :
    (replies b book used rs (aggregate cfg plans (forget env) (requests s xs) (log out)
      w.numeric.ledger))[l.length]? = some (some v) ↔ Valid cfg plans s xs w z b book used rs l r v := by
  rw [position split,Option.some.injEq,Option.bind_eq_some_iff]
  simp only [authorize_iff,lookup checked start,Option.map_eq_some_iff]
  constructor
  · rintro ⟨t,approve,a,pick,rfl⟩
    obtain ⟨mem,balanceKey,pk,safe,owner,only⟩ := selected pick
    let fallback : RequestBook.Ticket → SourceScope.Defaults n := fun k =>
      let u : AssetIntent.Ticket := ⟨k.1,k.2,"","","",⟨"",[]⟩,[]⟩
      ⟨window.venue u,window.basket u⟩
    have close := (checked.original.original fallback).physical.closing
    refine ⟨t,a,approve,approve.member,approve.authorized,NativeStatementTicket.consumed split approve,
      pick,mem,balanceKey,pk,safe,owner,only,rfl,?_,?_⟩
    · rw [← balanceKey,key,close.balances]; rfl
    · rw [← balanceKey,key,start.balances]
      exact SourceStatement.equation _ _ _ _
  rintro ⟨t,a,approve,_,_,_,pick,_,_,_,_,_,_,eq,_⟩
  exact ⟨t,approve,a,pick,eq.symm⟩

open NativeDisclosure (verifier capture)
open NativeDirect (Row)
open NativeRestart (Chain)
open NativeProgram (Call)
open MultiSigner (Directory invocations)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open PostedHistory (posted)
open NativeSourceReview (policy evidence)
open NativeShared (constrained)
open SharedSafety (Coherent)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : AssetIntent.Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (cfg : Settings n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (limits : List (Limit n)),
    window.initial s → Coherent (MultiSigner.events xs) →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches cfg.layout s w.numeric.ledger → LedgerScale.Safe cfg.layout.scale s →
    LedgerScale.Budget cfg.layout.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book cfg.chain cfg.encoding cfg.protect cfg.layout limits
      (capture s (inputs xs) cfg.protect w.numeric.ledger rs cs) = some out →
    let d := policy network users ρ book s xs
    ∀ ticks, (posted s xs).all (HookEvidence.check d ticks) = true →
      let env := evidence entries table fs d word window ticks
      ∃ tape code, NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code ∧
        ∀ opening (audiences : Readers) snapshot plans tickets used attempts l r tail v,
        attempts = l ++ r :: tail →
        let b : Base := ⟨network,cfg.chain,opening,audiences.totals,snapshot⟩
        (∀ c : Base, c.audience = audiences.detail → ∀ t u,
          StatementMessage.encode (describe b t) ≠ StatementMessage.encode (describe c u)) ∧
        ((replies b tickets used attempts (aggregate cfg plans (forget env)
          (requests s xs) (log out) w.numeric.ledger))[l.length]? = some (some v) ↔
          Valid cfg plans s xs w z b tickets used attempts l r v)

theorem verified {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (base : NativeBranchProof.Checked entries table fs) : Checked entries table fs := by
  intro n p network users ρ word window book s xs cfg w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks env
  obtain ⟨tape,code,proof⟩ := base network users ρ word window book s xs cfg.chain cfg.encoding
    cfg.protect cfg.layout w cs rs z out limits initial directory codec start safe budget exec made ticks hooks
  refine ⟨tape,code,proof,?_⟩
  intro opening audiences snapshot plans tickets used attempts l r tail v split b
  exact ⟨fun _ right => separate (a := audiences) rfl right,released proof start split⟩

end SoraSwap.NativeBranchAccess

