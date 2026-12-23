/- SPDX-License-Identifier: Apache-2.0 -/
import NativeOperationView

/-! Each signed receipt has the same opening and closing quantities
and visible specifications as the actual cuts in Iroha's event replay. -/
namespace SoraSwap.NativeOperationStates
open PrivateHistory (Observation)
open NativeSeries (Settings Block Runs steps)
open NativePortfolio (Plan)
open NativePortfolioProof (events)
open NativeCompact (Record)
open NativeProgram (Store)
open NativePhysicalTrace (relevant)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open Iroha (LedgerEvent)


variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {d : Settings n} {bs : List (Block p n)}
  {s : Ledger.State n} {w z : Store} {os : List Record}
  {plans : List (Plan n)} {xs : List (Observation p)}
  {pre post : List LedgerEvent} {e : LedgerEvent}
  {a : NativePrivateRelease.Inspection}

open NativeOperationReplay (Boundary Same)
open NativeOperation (Receipt)
open NativeOperationAmounts (Order)
open PostedLeg (log)
open MultiSigner (ledger)
open NativeFundingPeak (quantity)
open FundingLedger (amount)
open Iroha (replay)

variable {i : Nat} {root : Entry} {op : Ledger.Op n} {u v : Ledger.State n}
  {l r : Iroha.Ledger}

def AtCut (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (pre post : List LedgerEvent) :=
  Boundary d.layout s w.numeric.ledger (log s (steps bs)) pre post
    (ledger s (steps bs)) z.numeric.ledger

structure Applied (d : Settings n) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (u v : Ledger.State n) (l r : Iroha.Ledger) : Prop where
  before : AtCut d s w bs z pre (e :: post) u l
  step : e.apply l = .ok r
  after : AtCut d s w bs z (pre ++ [e]) post v r
  accounts : r.account = l.account
  cells : ∀ c, quantity d.layout l c = amount u c ∧ quantity d.layout r c = amount v c

theorem Applied.unique {b f : Iroha.Ledger} (one : Applied d s w bs z pre e post u v l r)
    (two : Applied d s w bs z pre e post u v b f) : l = b ∧ r = f :=
  ⟨(one.before.unique two.before).2,(one.after.unique two.after).2⟩

theorem observed {other : List LedgerEvent} {start finish : Iroha.Ledger}
    (one : AtCut d s w bs z pre post u l) (same : Same w.numeric.ledger start)
    (kept : pre.filter relevant = other.filter relevant)
    (ran : replay other start = .ok finish) :
    Same l finish ∧ (l = finish ↔ NativeOperationView.Extra w.numeric.ledger start l pre other) :=
  ⟨NativeOperationView.compare same kept one.prior ran,NativeOperationView.exact same kept one.prior ran⟩

structure Checked (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (plans : List (Plan n)) (s : Ledger.State n) (w : Store) (bs : List (Block p n))
    (z : Store) (os : List Record) (xs : List (Observation p)) : Prop where
  full : replay (events os) w.numeric.ledger = .ok z.numeric.ledger
  every : ∀ pre post, events os = pre ++ post → ∃ u l, AtCut d s w bs z pre post u l
  posted : ∀ i pre e post root op u v,
    Receipt table fs d plans s bs xs os i pre e post root op u v →
    ∃ l r, Applied d s w bs z pre e post u v l r

theorem verified (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (prior : NativeRequest.Report entries table fs d plans s w bs z os xs a)
    (order : Order d s bs os) : Checked table fs d plans s w bs z os xs := by
  have signedOK := prior.payment.signed.payment.signed
  obtain ⟨wallet,mem⟩ := List.exists_mem_of_ne_nil plans
    signedOK.payment.history.credentials.portfolio.nonempty
  obtain ⟨_,series⟩ := (signedOK.audits wallet mem).series
  have host : replay (events os) w.numeric.ledger = .ok z.numeric.ledger := by
    rw [events,series.assembled.shape]
    exact series.assembled.native.history.segmented.replayed
  have every : ∀ pre post, events os = pre ++ post → ∃ u l, AtCut d s w bs z pre post u l :=
    fun _ _ split => NativeOperationReplay.cut initial order (AssetReplay.reconstruct _ _) host split
  refine ⟨host,every,?_⟩
  intro i pre e post root op u v proof
  obtain ⟨b,l,before⟩ := every pre (e :: post) proof.event.cut
  obtain ⟨f,r,after⟩ := every (pre ++ [e]) post (by simp [proof.event.cut])
  have left := before.before
  rw [proof.event.rank,proof.frames.before] at left
  have right := after.before
  have rank : ((pre ++ [e]).filter relevant).length = i + 1 := by
    simp [proof.event.live,proof.event.rank]
  rw [rank,proof.frames.after] at right
  cases left
  cases right
  have app : e.apply l = .ok r := by
    have ok := after.prior
    rw [Iroha.replay_append,before.prior] at ok
    obtain ⟨y,applied,stop⟩ := Iroha.replay_cons_ok (es := []) (e := e) (l := l) ok
    cases stop
    exact applied
  have endRow := proof.frames.after
  rw [List.take_add_one,proof.frames.row,Option.toList_some,AssetReplay.append,
    proof.frames.before,Option.bind_some,AssetReplay.cons] at endRow
  obtain ⟨t,step,done⟩ := Option.bind_eq_some_iff.mp endRow
  have same := (NativeScale.agree before.matched step (proof.native.symm ▸ app)).2
  exact ⟨l,r,before,app,after,same,fun c =>
    ⟨NativeFundingPeak.correspondence before.matched c,
      NativeFundingPeak.correspondence after.matched c⟩⟩

end SoraSwap.NativeOperationStates
