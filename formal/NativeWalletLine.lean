/- SPDX-License-Identifier: Apache-2.0 -/
import NativeWalletCuts

/-! One ordinal in a wallet's statement picks one signed operation and
both of its replay states. All evidence below stays in Prop. -/
namespace SoraSwap.NativeWalletLine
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

open NativeOperationReadings (Reveals Readings)
open NativeOperationStates (Applied)
open NativeWalletCuts (Reading)
open NativeWalletAuthority (Debited)
open NativePhysicalTrace (relevant)
open WalletRows (answer)

variable {l r : Iroha.Ledger} {x : Flow}

structure Line (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (plans : List (Plan n)) (b : Plan n) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record) (xs : List (Observation p))
    (i : Nat) (x : Flow) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent)
    (root : Entry) (op : Ledger.Op n) (u v : Ledger.State n) (l r : Iroha.Ledger) : Prop where
  position : RetainedEvent.At (keep (key d b)) (events os) i pre e post
  movement : delta (key d b) e = x
  signed : Receipt table fs d plans s bs xs os (pre.filter relevant).length pre e post root op u v
  applied : Applied d s w bs z pre e post u v l r
  record : Reveals os pre e post l r
  before : Reading d b s w bs z os i pre (e :: post) u l
  after : Reading d b s w bs z os (i+1) (pre ++ [e]) post v r
  prior : x.need ≤ l.amount (key d b)
  transition : r.amount (key d b) + x.need = l.amount (key d b) + x.left
  spend : volume (paid (key d b)) pre + x.need = volume (paid (key d b)) (pre ++ [e])
  debit : 0 < x.need → Debited d plans b s bs xs pre e root op u v

theorem Line.unique {more tail : List LedgerEvent} {f : LedgerEvent} {other : Entry}
    {q : Ledger.Op n} {g h : Ledger.State n} {c t : Iroha.Ledger} {y : Flow}
    (one : Line table fs d plans b s w bs z os xs i x pre e post root op u v l r)
    (two : Line table fs d plans b s w bs z os xs i y more f tail other q g h c t) :
    x = y ∧ pre = more ∧ e = f ∧ post = tail ∧ root = other ∧ op = q ∧ u = g ∧ v = h ∧
    l = c ∧ r = t := by
  obtain ⟨rfl,rfl,rfl⟩ := one.position.unique two.position
  obtain ⟨_,_,_,rfl,rfl,rfl,rfl⟩ := one.signed.unique two.signed
  exact ⟨one.movement.symm.trans two.movement,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    one.applied.unique two.applied⟩

theorem Line.order {j : Nat} {more tail : List LedgerEvent} {f : LedgerEvent} {other : Entry}
    {q : Ledger.Op n} {g h : Ledger.State n} {c t : Iroha.Ledger} {y : Flow}
    (one : Line table fs d plans b s w bs z os xs i x pre e post root op u v l r)
    (two : Line table fs d plans b s w bs z os xs j y more f tail other q g h c t) :
    (i < j ↔ pre.length < more.length) ∧
      (i < j ↔ (pre.filter relevant).length < (more.filter relevant).length) :=
  ⟨(one.position.order two.position).symm,
    (one.position.order two.position).symm.trans (one.signed.event.order two.signed.event)⟩

theorem line (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (seen : Readings table fs d plans s w bs z os xs)
    (member : b ∈ plans) (whereAt : RetainedEvent.At (keep (key d b)) (events os) i pre e post) :
    ∃ root op u v l r, Line table fs d plans b s w bs z os xs i (delta (key d b) e)
      pre e post root op u v l r := by
  have live := (NativeWalletMovements.active whereAt.live).1
  obtain ⟨root,op,u,v,proof⟩ := report.physical (pre.filter relevant).length pre e post
    ⟨whereAt.cut,live,rfl⟩
  obtain ⟨l,r,applied,record⟩ := seen.every _ _ _ _ _ _ _ _ proof
  have before := NativeWalletCuts.at_cut initial report member whereAt.cut applied.before
  have postCut : events os = (pre ++ [e]) ++ post := by simp [whereAt.cut]
  have after := NativeWalletCuts.at_cut initial report member postCut applied.after
  have rank := NativeWalletMovements.rank whereAt
  have next : (project (key d b) (pre ++ [e])).length = i + 1 := by
    rw [NativeWalletMovements.append,NativeWalletMovements.take whereAt.live,List.length_append,rank]
    rfl
  rw [rank] at before
  rw [next] at after
  have kind : NativeWallet.principal e := by
    rw [← proof.native]
    cases op with
    | mk asset action => cases action <;> trivial
  obtain ⟨enough,change⟩ := NativeWallet.one applied.step kind (key d b)
  refine ⟨root,op,u,v,l,r,whereAt,rfl,proof,applied,record,before,after,enough,change,?_,
    NativeWalletAuthority.debit report member proof⟩
  simp [volume,delta]

theorem exact (initial : NativeScale.Matches d.layout s w.numeric.ledger)
    (report : NativeSignedOperations.Report entries table fs d plans s w bs z os xs a)
    (seen : Readings table fs d plans s w bs z os xs) (member : b ∈ plans) :
    (project (key d b) (events os))[i]? = some x ↔
      ∃ pre e post root op u v l r, Line table fs d plans b s w bs z os xs i x
        pre e post root op u v l r := by
  rw [NativeWalletMovements.row]
  constructor
  · rintro ⟨pre,e,post,atRow,rfl⟩
    exact ⟨pre,e,post,line initial report seen member atRow⟩
  · rintro ⟨pre,e,post,root,op,u,v,l,r,proof⟩
    exact ⟨pre,e,post,proof.position,proof.movement⟩

end SoraSwap.NativeWalletLine
