/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletBalances
import NativeWalletTotals

/-! A single replay state explains all the individual wallet readings and each
asset's spending total. Local balance queries can discard gross amounts. -/
namespace SoraSwap.NativeWalletPortfolio
open NativeSeries (Settings Block)
open NativeProgram (Store)
open NativePortfolio (Plan key)
open NativeCompact (Record)
open NativePortfolioProof (events)
open NativePrivateRelease (Inspection)
open SignerTimeline (Population)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)
open NativeWallet (paid volume)
open NativeWalletMovements (project)
open FundingPlan (Flow)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)} {a : Inspection}
  {pre post : List LedgerEvent}

open NativeWalletSelection (target Target)
open NativeWalletStatement (release)
open NativeWalletCoverage (Report)
open NativeWalletBalances (read retain atIndex)
open NativeWalletTotals (actual check spent Reconciled)
open NativePortfolioProof (group reserve)
open NativeDebitCover (gross)


def balances (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) (t : Target) :=
  retain (release table fs d plans s w bs xs a t)

theorem withheld {t : Target} : balances table fs d plans s w bs xs a t = none ↔
    NativeWalletSelection.select d plans t = none ∨
      NativeRequest.release table fs d plans s w bs xs a = none := by
  simp [balances,retain,NativeWalletStatement.withheld]

structure Snapshot (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (xs : List (Observation p)) (a : Inspection)
    (pre post : List LedgerEvent) : Prop where
  common : ∃ u l, NativeOperationStates.AtCut d s w bs z pre post u l ∧
    ∀ b ∈ plans,
      let who := target d b
      let index := (project (key d b) pre).length
      let opening := actual d w b
      WalletRows.answer (release table fs d plans s w bs xs a who) opening index =
        some (l.amount (key d b),volume (paid (key d b)) pre) ∧
      read (balances table fs d plans s w bs xs a who) opening index =
        some (l.amount (key d b)) ∧
      l.amount (key d b) = u.balance b.wallet.asset b.wallet.account
  totals : ∀ asset, Reconciled d plans w bs asset pre (release table fs d plans s w bs xs a)

theorem snapshot (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) (split : events os = pre ++ post) :
    Snapshot table fs d plans s w bs z xs a pre post := by
  obtain ⟨u,l,point,each⟩ := NativeWalletTotals.simultaneous report active split
  refine ⟨⟨u,l,point,?_⟩,fun asset => NativeWalletTotals.cut report active asset split⟩
  intro b member
  have result := each b member
  unfold NativeWalletTotals.reading at result
  have yes := report.all active b member
  obtain ⟨v,r,_,_,same,_,agrees,_⟩ := yes.physical _ _ split
  obtain ⟨rfl,rfl⟩ := NativeOperationReplay.Boundary.unique point same
  refine ⟨result,?_,agrees⟩
  rw [balances,NativeWalletBalances.correct,result]; rfl

structure Accounted (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  coverage : Report entries table fs d plans s w bs z os xs a
  every : ∀ pre post, events os = pre ++ post → Snapshot table fs d plans s w bs z xs a pre post
  recover : ∀ b ∈ plans, ∀ i,
    let summary := balances table fs d plans s w bs xs a (target d b)
    NativeFundingView.recover (fun q => read summary q i) b.maximum = atIndex summary i
  exact : ∀ asset offered, check d plans asset (NativeRequest.release table fs d plans s w bs xs a)
      offered = true ↔ offered = (group d asset plans).map (fun b => project (key d b) (events os))
  final : ∀ asset offered, check d plans asset (NativeRequest.release table fs d plans s w bs xs a)
      offered = true →
    spent offered = volume (gross d.protect asset) (events os) ∧
    spent offered ≤ ((group d asset plans).map (reserve bs)).sum ∧
    ((group d asset plans).map (reserve bs)).sum ≤ ((group d asset plans).map Plan.maximum).sum

theorem combine (report : Report entries table fs d plans s w bs z os xs a)
    (active : bs ≠ []) : Accounted entries table fs d plans s w bs z os xs a := by
  refine ⟨report,fun _ _ => snapshot report active,?_,
    fun _ _ => NativeWalletTotals.check_iff report active,
    fun _ _ => NativeWalletTotals.final report active⟩
  intro b member i
  apply NativeWalletBalances.recover
  have yes := report.all active b member
  rw [yes.output]
  exact yes.bounded

def Checked (entries : List AssetAccess.Entry) (table : List AssetPath.Rule)
    (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : SignerTimeline.Population} (d : NativeSeries.Settings n)
    (plans : List (NativePortfolio.Plan n)) (s : Ledger.State n) (w : NativeProgram.Store)
    (bs : List (NativeSeries.Block p n)) (z : NativeProgram.Store) (os : List Record)
    (xs : List (PrivateHistory.Observation p)) (a : NativePrivateRelease.Inspection),
    NativePrivateHistory.Linked EdPublic.derive bs xs →
    InlineEnrollment.Provided EdPublic.derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    NativeSeries.Runs d s w bs z →
    NativeRequest.release table fs d plans s w bs xs a = some os →
    bs ≠ [] → Accounted entries table fs d plans s w bs z os xs a

theorem verified (prior : NativeWalletCoverage.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok active
  exact combine (prior d plans s w bs z os xs a seen inputs codec initial safe runs ok) active

end SoraSwap.NativeWalletPortfolio
