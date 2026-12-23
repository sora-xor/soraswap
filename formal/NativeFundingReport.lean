/- SPDX-License-Identifier: Apache-2.0 -/
import NativeFundingPeak
import NativeDelegatedPost
import NativePrivatePayment

/-!
A physical funding audit for general native series and private payments.
The required opening amounts depend only on the public layout and
the recorded events. Authorization and admission still require the full
private evidence. The summary need not be published.
-/
namespace SoraSwap.NativeFundingReport
open NativeSeries (Settings Block Runs steps packets)
open NativeFundingPeak (quantity summary operations Witness)
open NativePortfolio (Plan select)
open NativeProgram (Store)
open NativeCompact (Record)
open NativePortfolioProof (events)
open NativePrivateHistory (Linked output)
open NativePrivatePayment (Via)
open NativeScale (Layout Matches)
open SignerTimeline (Population)
open CredentialBinding (Derive)
open PrivateHistory (Observation)
open AssetAccess (Entry)
open AssetPath (Rule)
open FundingLedger (Cell amount)
open FundingPlan (total close)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record} {maximum : Nat}
  {plans : List (Plan n)} {xs : List (Observation p)} {derive : Derive}

structure Balances (m : Layout n) (w z : Store) (os : List Record) (c : Cell n) : Prop where
  covered : (summary m os c).need ≤ quantity m w.numeric.ledger c
  final : quantity m z.numeric.ledger c = close (summary m os c) (quantity m w.numeric.ledger c)
  prefixes : FundingPlan.Prefixes (NativeFundingPeak.flow m c) (quantity m w.numeric.ledger c) (events os)
  exact : quantity m z.numeric.ledger c + (summary m os c).need =
    quantity m w.numeric.ledger c + (summary m os c).left

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (os : List Record) : Prop where
  series : ∃ maximum, NativeSeriesProof.Report entries table fs d s w bs z os maximum
  history : FundingHistory.Report entries s (MultiSigner.invocations (steps bs))
  products : NativeDelegatedPost.Intervals entries table fs d s w bs z os
  amounts : ∀ c, summary d.layout os c = total (FundingLedger.change c) (operations s bs)
  every : ∀ c, Balances d.layout w z os c
  peak : ∀ c, 0 < (summary d.layout os c).need →
    ∃ pre e post, Witness entries table fs d s w bs z os c pre e post

theorem report (funding : FundingHistory.Checked entries)
    (initial : Matches d.layout s w.numeric.ledger) (runs : Runs d s w bs z)
    (r : NativeSeriesProof.Report entries table fs d s w bs z os maximum) :
    Report entries table fs d s w bs z os := by
  have history := funding s _ r.mapped
  refine ⟨⟨maximum,r⟩,history,NativeDelegatedPost.intervals runs r,NativeFundingPeak.exact r,?_,
    fun _ pos => NativeFundingPeak.witness r pos⟩
  intro c
  have enough : (summary d.layout os c).need ≤ quantity d.layout w.numeric.ledger c := by
    rw [NativeFundingPeak.exact r,NativeFundingPeak.correspondence initial]
    exact history.total.funded c
  have eq : quantity d.layout z.numeric.ledger c =
      close (summary d.layout os c) (quantity d.layout w.numeric.ledger c) := by
    rw [NativeFundingPeak.correspondence initial,NativeFundingPeak.correspondence r.closing,
      NativeFundingPeak.exact r]
    exact history.total.endpoints c
  exact ⟨enough,eq,FundingPlan.prefixes.mp enough,(FundingPlan.exact enough).mp eq.symm⟩

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (maximum : Nat),
    SharedSafety.Coherent (MultiSigner.events (steps bs)) → (∀ k, p.fields k = BodyCodec.decode) →
    Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    NativeSeries.audit table fs d maximum (packets table d s w bs) = some os →
    Report entries table fs d s w bs z os

theorem verified (funding : FundingHistory.Checked entries)
    (full : NativeSeriesProof.Checked entries table fs) : Checked entries table fs := by
  intro n p d s w bs z os maximum directory codec initial safe runs ok
  exact report funding initial runs (full d s w bs z os maximum directory codec initial safe runs ok)

theorem changeWallet (runs : Runs d s w bs z) (a : Plan n) : Runs (select d a) s w bs z := by
  induction runs with
  | nil => exact .nil _ _
  | cons one _ ih => exact .cons ⟨one.initial,one.budget,one.execution⟩ ih

structure Signed (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) : Prop where
  payment : NativePrivatePayment.Report entries table fs derive d plans s w bs z os xs
  audits : ∀ a ∈ plans, Report entries table fs (select d a) s w bs z os
  authorization : ∀ a ∈ plans, ∀ c, 0 < (summary d.layout os c).need →
    ∃ pre e post, Witness entries table fs (select d a) s w bs z os c pre e post ∧
      NativeCredentials.Authorized derive d s bs pre e post (Via derive d plans s bs xs pre e)

def Private (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs derive d plans s w bs xs = some os →
    Signed entries table fs derive d plans s w bs z os xs

theorem attributed (funding : FundingHistory.Checked entries)
    (full : NativePrivatePayment.Checked entries table fs) : Private entries table fs := by
  intro n p derive d plans s w bs z os xs seen codec initial safe runs ok
  have payment := full derive d plans s w bs z os xs seen codec initial safe runs ok
  have audits (a : Plan n) (hit : a ∈ plans) :=
    report funding (d := select d a) initial (changeWallet runs a)
      (payment.history.credentials.portfolio.each a hit)
  refine ⟨payment,audits,?_⟩
  intro a hit c pos
  obtain ⟨pre,e,post,peak⟩ := (audits a hit).peak c pos
  exact ⟨pre,e,post,peak,payment.every pre e post peak.1.miss.cut peak.2.1⟩

theorem same_trace {other : List Record} (m : Layout n) (same : events os = events other) :
    summary m os = summary m other := by
  funext c
  rw [summary,summary,same]

end SoraSwap.NativeFundingReport
