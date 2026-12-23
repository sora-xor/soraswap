/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowProof
import NativeBranchAccess

/-! An idle statement still reveals an opening balance. The optional
restricted reader withholds even that statement for any protected route
account, keeping the same signed challenge and single-use nonce policy. -/
namespace SoraSwap.NativeEscrowAccess
open NativeStatementTicket (Base Ticket describe Approved spent)
open NativeBranchAccess (aggregate replies Readers Valid answer position)
open NativeEscrowChain (routes)
open NativeEscrowProof (Unchanged)
open NativePortfolio (Plan key)
open NativeSeries (Settings)
open NativeBranchStream (log)
open NativeCompact (Record)
open NativeProgram (Store)
open NativeContinuity (Window)
open NativeShared (Limit)
open SourceReplay (requests)
open SiteCandidates (forget)
open MultiSigner (Step)
open SignerTimeline (Population)
open StatementAuthority (Attempt)
open StatementPermit (authorize authorize_iff)
open StateRoot (Word Bytes)
open SourceStatement (Statement)

variable {n : Nat} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
    {w z : Store} {cfg : Settings n} {plans : List (Plan n)} {b : Base} {tickets : List Ticket}
    {used : List Word} {rs l tail : List Attempt} {r : Attempt} {t : Ticket}
    {v : Statement} {read : Ticket → Option Statement}

def restrict (w : Store) (read : Ticket → Option Statement) (t : Ticket) :=
  if t.target.balance.account ∈ routes w then none else read t

def Outside (w : Store) (b : Base) (tickets : List Ticket) (used : List Word)
    (l : List Attempt) (r : Attempt) :=
  ∃ t, Approved b tickets used l r t ∧ t.target.balance.account ∉ routes w

theorem withheld (split : rs = l ++ r :: tail) (approved : Approved b tickets used l r t)
    (listed : t.target.balance.account ∈ routes w) :
    (replies b tickets used rs (restrict w read))[l.length]? = some none ∧
      t.nonce ∈ spent b tickets used rs := by
  rw [position split,authorize_iff.mpr approved,Option.bind_some,restrict,ite_eq_left listed]
  exact ⟨rfl,NativeStatementTicket.consumed split approved⟩

theorem release (split : rs = l ++ r :: tail) :
    (replies b tickets used rs (restrict w read))[l.length]? = some (some v) ↔
      (replies b tickets used rs read)[l.length]? = some (some v) ∧
        Outside w b tickets used l r := by
  rw [position split,position split]
  cases choice : authorize (describe b) tickets (spent b tickets used l) r with
  | none => simp
  | some selected =>
    have grant : Approved b tickets used l r selected := authorize_iff.mp choice
    simp only [Option.bind_some,Option.some.injEq]
    constructor
    · intro yes
      unfold restrict at yes
      split at yes
      · contradiction
      · rename_i no
        exact ⟨yes,selected,grant,no⟩
    rintro ⟨yes,other,approved,absent⟩
    cases NativeStatementTicket.uniqueness grant approved
    rw [restrict,ite_eq_right absent,yes]

theorem idle (wallets : Unchanged s xs cfg.layout w)
    (ok : Valid cfg plans s xs w z b tickets used rs l r v)
    (approved : Approved b tickets used l r t)
    (listed : t.target.balance.account ∈ routes w) :
    v.gross = ⟨0,0⟩ ∧ v.closing = w.numeric.ledger.amount t.target.balance := by
  obtain ⟨u,a,grant,_,_,_,_,_,target,_,_,_,_,rfl,_,equation⟩ := ok
  cases NativeStatementTicket.uniqueness approved grant
  rw [← target,key] at listed
  have zero := (wallets _ _ listed).1
  change (answer s xs a).gross = ⟨0,0⟩ at zero
  rw [zero] at equation
  exact ⟨zero,equation⟩

/-- Filtering adds no refusals for successful statements that actually
record a debit or credit. They already rule out route membership. -/
theorem active (wallets : Unchanged s xs cfg.layout w)
    (ok : Valid cfg plans s xs w z b tickets used rs l r v)
    (nonzero : v.gross ≠ ⟨0,0⟩) : Outside w b tickets used l r := by
  obtain ⟨t,_,grant,_⟩ := id ok
  exact ⟨t,grant,fun listed => nonzero (idle wallets ok grant listed).1⟩

theorem privateReads {other : Ticket → Option Statement}
    (agree : ∀ l r tail t, rs = l ++ r :: tail → Approved b tickets used l r t →
      t.target.balance.account ∉ routes w → read t = other t) :
    replies b tickets used rs (restrict w read) = replies b tickets used rs (restrict w other) := by
  apply NativeBranchAccess.privateReads
  intro l r tail t split ok
  unfold restrict
  split
  · rfl
  · rename_i absent
    exact agree l r tail t split ok absent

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
      NativeEscrowProof.Result s xs cfg.layout w z cs out ∧
      ∃ tape code, NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code ∧
        ∀ opening (audiences : Readers) snapshot plans tickets used attempts l r tail v,
        attempts = l ++ r :: tail →
        let b : Base := ⟨network,cfg.chain,opening,audiences.totals,snapshot⟩
        (∀ c : Base, c.audience = audiences.detail → ∀ t u,
          StatementMessage.encode (describe b t) ≠ StatementMessage.encode (describe c u)) ∧
        ((replies b tickets used attempts (restrict w (aggregate cfg plans (forget env)
          (requests s xs) (log out) w.numeric.ledger)))[l.length]? = some (some v) ↔
          Valid cfg plans s xs w z b tickets used attempts l r v ∧ Outside w b tickets used l r) ∧
        (Valid cfg plans s xs w z b tickets used attempts l r v →
          v.gross ≠ ⟨0,0⟩ → Outside w b tickets used l r)

theorem verified {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (included : NativeEscrowProof.Checked entries table)
    (base : NativeBranchAccess.Checked entries table fs) : Checked entries table fs := by
  intro n p network users ρ word window book s xs cfg w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks env
  have post : NativeEscrowProof.Result s xs cfg.layout w z cs out := by
    unfold NativeShared.constrained at made
    split at made <;> try contradiction
    unfold NativeShared.audit NativeContinuity.audit NativeReview.audit at made
    dsimp only at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    split at made <;> try contradiction
    exact (included users s xs _ cfg.chain cfg.encoding cfg.protect cfg.layout w cs rs z out
      start safe budget exec (NativeSwapIntent.accepted.mp made).2).2
  obtain ⟨tape,code,proof,gate⟩ := base network users ρ word window book s xs cfg w cs rs z out
    limits initial directory codec start safe budget exec made ticks hooks
  refine ⟨post,tape,code,proof,?_⟩
  intro opening audiences snapshot plans tickets used attempts l r tail v split b
  obtain ⟨sep,original⟩ := gate opening audiences snapshot plans tickets used attempts l r tail v split
  exact ⟨sep,(release split).trans (and_congr_left' original),active post.wallets⟩

end SoraSwap.NativeEscrowAccess

