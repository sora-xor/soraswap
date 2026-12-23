/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletCheck

/-! The statement selection cannot omit a protected debit. Every protected
source has one enrolled plan, and every plan in a nonempty accepted series
passes the public-key binding even when it has no movements. -/
namespace SoraSwap.NativeWalletCoverage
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

open NativeWalletSelection (Target target select)
open NativeWalletStatement (Statement release)
open NativeWalletLine (Line)
open NativeOperationReadings (Readings)
open NativeSeries (packets)
open NativeOwnerRules (owner)
open NativeDebitCover (source)

variable {k : AssetKey} {t : Target} {ys : List Flow}

theorem owner_key (ok : NativeRequest.release table fs d plans s w bs xs a = some os)
    (active : bs ≠ []) (member : b ∈ plans) :
    (key d b).account = owner d.encoding b.wallet.key := by
  have signedOK := NativeEdRelease.underlying (NativeRequest.release_iff.mp ok).2
  have passed := (NativeEdVerify.output_iff.mp signedOK).2
  unfold NativePrivateHistory.output NativeCredentials.run at passed
  split at passed
  · obtain ⟨_,all,_⟩ := NativePortfolioProof.run_iff.mp passed
    have fits := (NativePortfolio.one_iff.mp (all b member)).1
    cases bs with
    | nil => contradiction
    | cons c more =>
      rw [NativePortfolio.fits,packets] at fits
      have allowed := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fits).2 _ List.mem_cons_self
      have screen := (Bool.and_eq_true_iff.mp allowed).1
      rw [Option.any_eq_true] at screen
      obtain ⟨packet,_,check⟩ := screen
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).1).2
  · contradiction

theorem enrolled (ok : NativeRequest.release table fs d plans s w bs xs a = some os)
    (coverage : NativeDebitCover.covered d.protect (plans.map (key d)) (events os) = true)
    (active : bs ≠ []) (member : b ∈ plans) :
    select d plans (target d b) = some b :=
  NativeWalletSelection.covered coverage member (owner_key ok active member)

theorem payer (positive : 0 < paid k e) : source e = some k := by
  cases e <;> simp [paid,source] at positive ⊢
  all_goals split at positive <;> simp_all

structure Charged (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (a : Inspection) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (k : AssetKey) (b : Plan n) : Prop where
  listed : b ∈ plans
  balance : key d b = k
  unique : ∀ c ∈ plans, key d c = k → c = b
  bound : Statement table fs d plans s w bs z os xs a (target d b) b (project k (events os))
  row : (project k (events os))[(project k pre).length]? = some (delta k e)
  proof : ∃ root op u v l r, Line table fs d plans b s w bs z os xs
    (project k pre).length (delta k e) pre e post root op u v l r ∧
    NativeWalletAuthority.Debited d plans b s bs xs pre e root op u v

theorem charge (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (seen : Readings table fs d plans s w bs z os xs)
    (whereAt : events os = pre ++ e :: post) (guarded : d.protect k.account = true)
    (positive : 0 < paid k e) :
    ∃ b, Charged table fs d plans s w bs z os xs a pre e post k b := by
  have audit := report.requests.payment.signed.payment.signed.payment.history.credentials.portfolio
  have member : e ∈ events os := by rw [whereAt]; simp
  obtain ⟨b,listed,rfl,unique⟩ := audit.unique e member k (payer positive) guarded
  have active : bs ≠ [] := by
    intro none
    have shape := (audit.each b listed).assembled.shape
    unfold events at member
    rw [shape,none] at member
    contradiction
  have selection := enrolled report.requests.released audit.coverage active listed
  have position : RetainedEvent.At (keep (key d b)) (events os)
      (project (key d b) pre).length pre e post :=
    ⟨whereAt,NativeWalletMovements.positive.mpr (.inl positive),by simp [project]⟩
  obtain ⟨root,op,u,v,l,r,line⟩ := NativeWalletLine.line initial report seen listed position
  exact ⟨b,listed,rfl,unique,NativeWalletStatement.statement initial report seen selection,
    NativeWalletMovements.row.mpr ⟨_,_,_,position,rfl⟩,root,op,u,v,l,r,line,line.debit positive⟩

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  signed : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a
  readings : Readings table fs d plans s w bs z os xs
  selected : ∀ t ys, release table fs d plans s w bs xs a t = some ys ↔
    ∃ b, Statement table fs d plans s w bs z os xs a t b ys
  checked : ∀ t ys, NativeWalletCheck.verify table fs d plans s w bs xs a t ys = true ↔
    ∃ b, Statement table fs d plans s w bs z os xs a t b ys
  all : bs ≠ [] → ∀ b ∈ plans,
    Statement table fs d plans s w bs z os xs a (target d b) b (project (key d b) (events os))
  every : ∀ pre e post k, events os = pre ++ e :: post → d.protect k.account = true →
    0 < paid k e → ∃ b, Charged table fs d plans s w bs z os xs a pre e post k b

theorem report (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (signed : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (readings : Readings table fs d plans s w bs z os xs) :
    Report entries table fs d plans s w bs z os xs a := by
  have selected : ∀ t ys, release table fs d plans s w bs xs a t = some ys ↔
      ∃ b, Statement table fs d plans s w bs z os xs a t b ys := by
    intro t ys
    constructor
    · intro presented
      obtain ⟨b,_,hit,_,_⟩ := NativeWalletSelection.present.mp presented
      have proof := NativeWalletStatement.statement initial signed readings hit
      cases Option.some.inj (proof.output.symm.trans presented)
      exact ⟨b,proof⟩
    · rintro ⟨_,proof⟩
      exact proof.output
  refine ⟨signed,readings,selected,fun t ys => NativeWalletCheck.correct.trans (selected t ys),
    ?_,fun _ _ _ _ => charge initial signed readings⟩
  · intro active b member
    have ok := signed.requests.payment.signed.payment.signed.payment.history.credentials.portfolio.coverage
    exact NativeWalletStatement.statement initial signed readings
      (enrolled signed.requests.released ok active member)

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
    Report entries table fs d plans s w bs z os xs a

theorem verified (prior : NativeOperationReadings.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok
  obtain ⟨signed,readings⟩ := prior d plans s w bs z os xs a seen inputs codec initial safe runs ok
  exact report initial signed readings

end SoraSwap.NativeWalletCoverage
