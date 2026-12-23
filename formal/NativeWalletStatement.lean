/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletLine
import NativeWalletDisclosure

/-! Retain only ordered amounts for an enrolled wallet after the same
private request checks. The selected plan and the evidence for every row
are logical witnesses and are not part of the result. -/
namespace SoraSwap.NativeWalletStatement
open NativeSeries (Settings Block steps requests)
open NativeProgram (Store)
open NativePortfolio (Plan key)
open NativeCompact (Record)
open NativePortfolioProof (events)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (AssetKey LedgerEvent)
open NativeOperation (Receipt)
open NativeWallet (paid received volume)
open NativeWalletMovements (project delta keep)
open FundingPlan (Flow)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection} {b : Plan n}
  {pre post : List LedgerEvent} {e : LedgerEvent} {i : Nat}
  {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}

open NativeWalletSelection (Target select view)
open NativeWalletCuts (Reading)
open NativeWalletLine (Line)
open WalletRows (answer Covers)
open NativeFundingPrivacy (cell)
open NativePortfolioProof (reserve)
open NativeOperationReadings (Readings)

variable {t : Target} {ys : List Flow}

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) (t : Target) :=
  view d plans t (NativeRequest.release table fs d plans s w bs xs a)

theorem ordered {other : List (Plan n)} (perm : plans.Perm other) :
    release table fs d plans s w bs xs a t = release table fs d other s w bs xs a t := by
  unfold release
  rw [NativeWalletDisclosure.reorder perm]
  unfold NativeRequest.release NativeEdRelease.release NativePrivateRelease.release
    NativePrivateHistory.output NativeCredentials.run
  rw [NativePortfolioProof.ordered perm]

theorem withheld : release table fs d plans s w bs xs a t = none ↔
    select d plans t = none ∨ NativeRequest.release table fs d plans s w bs xs a = none :=
  NativeWalletSelection.withheld

theorem none_of_scan (failed : NativeInlineRelease.scanned a = false) :
    release table fs d plans s w bs xs a t = none := by
  apply withheld.mpr
  right
  rw [NativeRequest.release,NativeEdRelease.denied failed]
  split <;> rfl

theorem none_of_digest (failed : NativeRequest.passed xs = false)
    (more : List (Observation p)) :
    release table fs d plans s w bs (xs ++ more) a t = none :=
  withheld.mpr (.inr (NativeRequest.refused failed more))

structure Statement (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) (t : Target) (b : Plan n) (ys : List Flow) : Prop where
  selected : select d plans t = some b
  listed : b ∈ plans
  identity : key d b = t.balance ∧ b.wallet.key = t.publicKey
  owner : d.protect t.balance.account = true ∧
    t.balance.account = NativeOwnerRules.owner d.encoding t.publicKey
  unique : ∀ c ∈ plans, key d c = t.balance → c = b
  approved : NativeRequest.release table fs d plans s w bs xs a = some os
  output : release table fs d plans s w bs xs a t = some ys
  rows : project (key d b) (events os) = ys
  funding : FundingPlan.total id ys = NativeFundingPeak.summary d.layout os (cell b)
  spent : FundingPlan.paid id ys = volume (paid (key d b)) (events os)
  income : FundingPlan.received id ys = volume (received (key d b)) (events os)
  budget : FundingPlan.paid id ys ≤ reserve bs b ∧ reserve bs b ≤ b.maximum
  supported : Covers (some ys) (w.numeric.ledger.amount t.balance)
  bounded : Covers (some ys) b.maximum
  closing : answer (some ys) (w.numeric.ledger.amount t.balance) ys.length =
    some (z.numeric.ledger.amount t.balance,FundingPlan.paid id ys)
  physical : ∀ pre post, events os = pre ++ post →
    ∃ u l, Reading d b s w bs z os (project (key d b) pre).length pre post u l
  boundaries : ∀ i, i ≤ ys.length ↔ ∃ pre post u l, Reading d b s w bs z os i pre post u l
  payments : ∀ i x, ys[i]? = some x ↔
    ∃ pre e post root op u v l r, Line table fs d plans b s w bs z os xs i x
      pre e post root op u v l r

theorem statement (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (seen : Readings table fs d plans s w bs z os xs)
    (hit : select d plans t = some b) :
    Statement table fs d plans s w bs z os xs a t b (project (key d b) (events os)) := by
  obtain ⟨member,same,pk,guarded,owns,unique⟩ := NativeWalletSelection.selected hit
  have approved := report.requests.released
  have check := report.requests.payment.signed.payment.signed
  have facts := (check.audits b member).every (cell b)
  have limits := (check.payment.history.credentials.portfolio.each b member).payments
  have amount := NativeWalletMovements.total_cell d b (events os)
  have result := NativeWalletMovements.amounts (key d b) (events os)
  have budget : FundingPlan.paid id (project (key d b) (events os)) ≤ reserve bs b :=
    Nat.le_trans (Nat.le_of_eq result.2.1) limits.2.1
  have opening : (FundingPlan.total id (project (key d b) (events os))).need ≤
      w.numeric.ledger.amount t.balance := by
    rw [amount,← same]
    exact facts.covered
  refine ⟨hit,member,⟨same,pk⟩,⟨guarded,owns⟩,unique,approved,?_,rfl,amount,result.2.1,
    result.2.2,⟨budget,limits.2.2.1⟩,?_,WalletRows.of_paid (Nat.le_trans budget limits.2.2.1),?_,?_,
    fun _ => NativeWalletCuts.exact initial report member,
    fun _ _ => NativeWalletLine.exact initial report seen member⟩
  · rw [release,approved,NativeWalletSelection.result_of hit]
  · rintro _ ⟨⟩
    exact opening
  · refine WalletRows.answer_iff.mpr ⟨_,rfl,Nat.le_refl _,?_⟩
    rw [List.take_length]
    refine ⟨opening,?_,rfl⟩
    rw [amount,← same]
    exact facts.final.symm
  · intro pre post split
    obtain ⟨u,l,cut⟩ := report.states.every pre post split
    exact ⟨u,l,NativeWalletCuts.at_cut initial report member split cut⟩

theorem Statement.fixed {other : List Record} {c : Plan n} {zs : List Flow}
    (one : Statement table fs d plans s w bs z os xs a t b ys)
    (two : Statement table fs d plans s w bs z other xs a t c zs) :
    os = other ∧ b = c ∧ ys = zs :=
  ⟨Option.some.inj (one.approved.symm.trans two.approved),
    Option.some.inj (one.selected.symm.trans two.selected),
    Option.some.inj (one.output.symm.trans two.output)⟩

theorem Statement.recover (one : Statement table fs d plans s w bs z os xs a t b ys)
    (i : Nat) :
    WalletRows.recover (answer (some ys) b.maximum) i = ys[i]? :=
  WalletRows.recover_eq one.bounded i

end SoraSwap.NativeWalletStatement
