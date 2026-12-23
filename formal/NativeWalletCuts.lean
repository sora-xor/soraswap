/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletAuthority

/-! Relate every wallet prefix to the complete physical ledger replay.
Several physical boundaries can correspond to the same local index. -/
namespace SoraSwap.NativeWalletCuts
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

open NativeWalletMovements (amounts rank)
open NativeFundingPrivacy (cell)
open NativeOperationStates (AtCut)
open WalletRows (answer)
open FundingPlan (close total Prefixes)
variable {k : AssetKey} {q x g : Nat} {es : List LedgerEvent} {l : Iroha.Ledger}

theorem answers (split : es = pre ++ post) :
    answer (some (project k es)) q (project k pre).length = some (x,g) ↔
      Prefixes (delta k) q pre ∧ x + volume (paid k) pre = q + volume (received k) pre ∧
      g = volume (paid k) pre := by
  have bound : (project k pre).length ≤ (project k es).length := by
    rw [split,NativeWalletMovements.append,List.length_append]; omega
  have eq : answer (some (project k es)) q (project k pre).length = some (x,g) ↔
      (total (delta k) pre).need ≤ q ∧ close (total (delta k) pre) q = x ∧
      volume (paid k) pre = g := by
    rw [WalletRows.answer_iff]
    constructor
    · rintro ⟨_,⟨⟩,_,ok⟩
      rwa [NativeWalletMovements.before split,(amounts k pre).1,(amounts k pre).2.1] at ok
    · intro ok
      refine ⟨_,rfl,bound,?_⟩
      rw [NativeWalletMovements.before split,(amounts k pre).1,(amounts k pre).2.1]
      exact ok
  rw [eq,← FundingPlan.prefixes]
  apply and_congr_right
  intro funded
  have net : close (total (delta k) pre) q + volume (paid k) pre =
      q + volume (received k) pre := FundingPlan.equation funded
  exact and_congr ⟨fun h => h ▸ net,fun h => Nat.add_right_cancel (net.trans h.symm)⟩ eq_comm

theorem physical (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (cut : AtCut d s w bs z pre post u l) (b : Plan n) :
    (total (delta (key d b)) pre).need ≤ w.numeric.ledger.amount (key d b) ∧
    close (total (delta (key d b)) pre) (w.numeric.ledger.amount (key d b)) =
      l.amount (key d b) := by
  change (total (NativeFundingPeak.flow d.layout (cell b)) pre).need ≤
      NativeFundingPeak.quantity d.layout w.numeric.ledger (cell b) ∧
    close (total (NativeFundingPeak.flow d.layout (cell b)) pre)
      (NativeFundingPeak.quantity d.layout w.numeric.ledger (cell b)) =
      NativeFundingPeak.quantity d.layout l (cell b)
  rw [NativeFundingPeak.correspondence initial,NativeFundingPeak.correspondence cut.matched,
    NativeFundingPeak.filtered,cut.order,NativeScale.events,NativeFundingPeak.mapped]
  have result := FundingHistory.posted cut.before
  exact ⟨result.funded _,(result.endpoints _).symm⟩

theorem value (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (split : events os = pre ++ post) (cut : AtCut d s w bs z pre post u l)
    (b : Plan n) :
    answer (some (project (key d b) (events os))) (w.numeric.ledger.amount (key d b))
      (project (key d b) pre).length =
        some (l.amount (key d b),volume (paid (key d b)) pre) := by
  obtain ⟨enough,eq⟩ := physical initial cut b
  apply (answers split).mpr
  refine ⟨FundingPlan.prefixes.mp enough,?_,rfl⟩
  rw [← eq]
  exact FundingPlan.equation enough

def Reading (d : Settings n) (b : Plan n) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (i : Nat)
    (pre post : List LedgerEvent) (u : Ledger.State n) (l : Iroha.Ledger) :=
  events os = pre ++ post ∧ (project (key d b) pre).length = i ∧
    AtCut d s w bs z pre post u l ∧
    answer (some (project (key d b) (events os))) (w.numeric.ledger.amount (key d b)) i =
      some (l.amount (key d b),volume (paid (key d b)) pre) ∧
    l.amount (key d b) = u.balance b.wallet.asset b.wallet.account ∧
    volume (paid (key d b)) pre ≤ b.maximum

theorem at_cut (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (listed : b ∈ plans) (split : events os = pre ++ post)
    (atPoint : AtCut d s w bs z pre post u l) :
    Reading d b s w bs z os (project (key d b) pre).length pre post u l := by
  have limits := (report.requests.payment.signed.payment.signed.payment.history.credentials.portfolio.each
    b listed).payments
  exact ⟨split,rfl,atPoint,value initial split atPoint b,atPoint.matched.balances _ _,
    Nat.le_trans (limits.2.2.2.1 pre post split) limits.2.2.1⟩

theorem exact (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (listed : b ∈ plans) :
    i ≤ (project (key d b) (events os)).length ↔
      ∃ pre post u l, Reading d b s w bs z os i pre post u l := by
  constructor
  · intro bound
    obtain ⟨l,r,whereAt,rfl⟩ := NativeWalletMovements.boundary bound
    obtain ⟨u,t,proof⟩ := report.states.every _ _ whereAt
    exact ⟨l,r,u,t,at_cut initial report listed whereAt proof⟩
  · rintro ⟨l,r,u,t,split,rfl,_⟩
    rw [split,NativeWalletMovements.append,List.length_append]; omega

theorem equal {pre' post' : List LedgerEvent} {r : Iroha.Ledger}
    (one : Reading d b s w bs z os i pre post u l)
    (two : Reading d b s w bs z os i pre' post' v r) :
    l.amount (key d b) = r.amount (key d b) ∧
    volume (paid (key d b)) pre = volume (paid (key d b)) pre' ∧
    u.balance b.wallet.asset b.wallet.account = v.balance b.wallet.asset b.wallet.account := by
  obtain ⟨eq,cost⟩ := Prod.mk.inj (Option.some.inj (one.2.2.2.1.symm.trans two.2.2.2.1))
  exact ⟨eq,cost,one.2.2.2.2.1.symm.trans (eq.trans two.2.2.2.2.1)⟩

end SoraSwap.NativeWalletCuts
