/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Cells
import SoraSwap.LiquidityPosted

/-! DLMM settlement configuration and ordered price cache. Previous
links are stored as real bin IDs and modeled in reflected coordinates.
The first key is read only while at least one bin is indexed. -/
namespace SoraSwap.CodeC10DlmmLayout
open CodeC10Cells (Query Claim Holds All)
open StateCell (Codec)
open StatePoint (Store)
open AssetValues (Value)
open AssetABI (Kind)
open LiquidityPosted (Manager State Ready)
open PostedHistory (Policy)

def owner := "dlmm.dlmm_pool"

def scalar (name : String) (kind : Kind) : Query :=
  ⟨⟨⟨name,none,.scalar kind⟩,0,"",kind⟩,none,none⟩

def column (name : String) (kind : Kind) (k : Int) (fallback : Option Value) : Query :=
  ⟨⟨⟨name,some .integer,.scalar kind⟩,0,"",kind⟩,some (.integer k),fallback⟩

def put (name : String) (v : Value) : Claim := ⟨scalar name v.kind,some v⟩

structure Names where
  base : String
  quote : String
  vault : String
  executor : String
  deriving DecidableEq

variable {n : Nat} {c : Manager n} {s : State n} {k : Int}
    {d : Policy n} {names : Names} {codec : Codec} {db : Store}

def identities (names : Names) : List Claim :=
  [put "BaseAsset" (.asset names.base),put "QuoteAsset" (.asset names.quote),
   put "VaultAccount" (.account names.vault),put "LaunchpadExecutorAccount" (.account names.executor)]

def limits (c : Manager n) : List Claim :=
  let t := c.pool.terms
  [put "PoolInitialized" (.integer 1),put "InitializationBin" (.integer c.cfg.initial),
   put "BinStep" (.integer c.cfg.step),put "FeePips" (.integer t.fee),
   put "ImpactCapBps" (.integer c.pool.impact),put "MaxBinsPerSwap" (.integer c.pool.limit),
   put "MinReserveBase" (.quantity t.minBase),put "MinReserveQuote" (.quantity t.minQuote),
   put "BinLiquidityCap" (.quantity t.liquidityCap)]

def cursor (a : BinCache.Pool) : List Claim :=
  [put "ActiveBin" (.integer a.active),put "InitialPrice" (.decimal a.fallback),
   put "IndexedBinCount" (.integer a.count)] ++
  if a.count = 0 then [] else [put "FirstIndexedBin" (.integer (a.next BinIndex.first))]

def price (a : BinCache.Pool) (k : Int) : Claim :=
  ⟨column "BinPrice" .decimal k none,(a.cache k).map fun p => Value.decimal p⟩

def forward (k : Int) := column "NextIndexedBin" .integer k (some (.integer BinIndex.last))
def previous (k : Int) := column "PreviousIndexedBin" .integer k (some (.integer BinIndex.first))

def links (a : BinCache.Pool) (k : Int) : List Claim :=
  [⟨forward k,some (.integer (a.next k))⟩,⟨previous k,some (.integer (-a.back (-k)))⟩]

def prices (s : State n) :=
  (s.now.cache.active :: s.market.keys).map (price s.now.cache)

def directions (s : State n) :=
  (s.now.cache.active :: s.market.live).flatMap (links s.now.cache)

def layout (c : Manager n) (s : State n) (names : Names) :=
  identities names ++ limits c ++ cursor s.now.cache ++ prices s ++ directions s

def compatible (d : Policy n) (c : Manager n) (s : State n) (names : Names) : Bool :=
  let t := c.pool.terms
  let m := c.pool.market
  decide (d.resolve.asset names.base = some (m.asset true) ∧
    d.resolve.asset names.quote = some (m.asset false) ∧
    d.resolve.account names.vault = some m.vault ∧
    d.resolve.account names.executor = some c.cfg.executor ∧
    c.cfg.executor ≠ m.vault ∧
    d.resolve.storage.scale (m.asset true) = (t.baseScale.getD 28).val ∧
    d.resolve.storage.scale (m.asset false) = (t.quoteScale.getD 28).val ∧
    c.cfg.step = s.now.cache.step ∧ 0 < c.pool.limit ∧ c.pool.limit ≤ 64 ∧
    (t.liquidityCap ≠ 0 → t.minBase ≤ t.liquidityCap ∧ t.minQuote ≤ t.liquidityCap))

structure Resolved (d : Policy n) (c : Manager n) (s : State n) (names : Names) : Prop where
  base : d.resolve.asset names.base = some (s.market.asset true)
  quote : d.resolve.asset names.quote = some (s.market.asset false)
  vault : d.resolve.account names.vault = some s.market.vault
  executor : d.resolve.account names.executor = some c.cfg.executor
  separate : c.cfg.executor ≠ s.market.vault
  distinct : names.base ≠ names.quote
  baseTick : c.cfg.baseTick = 10 ^ (28 - d.resolve.storage.scale (s.market.asset true))
  quoteTick : c.cfg.quoteTick = 10 ^ (28 - d.resolve.storage.scale (s.market.asset false))
  step : c.cfg.step = s.now.cache.step
  limit : 0 < c.pool.limit ∧ c.pool.limit ≤ 64
  cap : c.pool.terms.liquidityCap ≠ 0 →
    c.pool.terms.minBase ≤ c.pool.terms.liquidityCap ∧
    c.pool.terms.minQuote ≤ c.pool.terms.liquidityCap

theorem resolved (ready : Ready c s) (ok : compatible d c s names = true) :
    Resolved d c s names := by
  have saved := LiquidityHistory.preserved ready.2
  simp only [compatible,decide_eq_true_eq,← saved.asset,← saved.vault] at ok
  obtain ⟨base,quote,vault,executor,diff,b,q,step,lo,hi,cap⟩ := ok
  refine ⟨base,quote,vault,executor,diff,?_,?_,?_,step,⟨lo,hi⟩,cap⟩
  · intro eq
    rw [eq,quote] at base
    exact s.market.distinct (Option.some.inj base).symm
  · rw [b,c.base]; rfl
  · rw [q,c.quote]; rfl

structure Bound (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (names : Names) (db : Store) : Prop where
  resolved : Resolved d c s names
  ids : All codec owner c.pool.poolAddress db (identities names)
  terms : All codec owner c.pool.poolAddress db (limits c)
  active : All codec owner c.pool.poolAddress db (cursor s.now.cache)
  cache : ∀ k, k = s.now.cache.active ∨ k ∈ s.market.keys →
    Holds codec owner c.pool.poolAddress db (price s.now.cache k)
  steps : ∀ k, k = s.now.cache.active ∨ k ∈ s.market.live →
    All codec owner c.pool.poolAddress db (links s.now.cache k)
  valid : BinCache.Sound s.now.cache s.market.live

theorem bound (ready : Ready c s) (ok : compatible d c s names = true)
    (stored : All codec owner c.pool.poolAddress db (layout c s names)) :
    Bound codec d c s names db := by
  simp only [layout,CodeC10Cells.append] at stored
  obtain ⟨⟨⟨⟨a,b⟩,h⟩,p⟩,l⟩ := stored
  refine ⟨resolved ready ok,a,b,h,?_,?_,(LiquidityHistory.preserved ready.2).sound.index⟩
  · exact fun k mem => p _ (List.mem_map.mpr ⟨k,List.mem_cons.mpr mem,rfl⟩)
  · exact fun k mem q hit => l _ (List.mem_flatMap.mpr ⟨k,List.mem_cons.mpr mem,hit⟩)

theorem pricing (ok : Bound codec d c s names db) (hit : k ∈ s.market.live) :
    ∃ p, BinPrice.price k c.cfg.step = some p ∧ s.now.cache.cache k = some p ∧
      Holds codec owner c.pool.poolAddress db
        ⟨column "BinPrice" .decimal k none,some (.decimal p)⟩ ∧
      BinIndex.Link s.market.live k (s.now.cache.next k) ∧
      BinIndex.Link (BinIndex.reflect s.market.live) (-k) (s.now.cache.back (-k)) := by
  obtain ⟨p,eq⟩ := Option.isSome_iff_exists.mp ((ok.valid.members k).mpr hit)
  have cell := ok.cache k (.inr (s.market.included k hit))
  simp only [price,eq] at cell
  rw [ok.resolved.step]
  exact ⟨p,ok.valid.prices k p eq,eq,cell,ok.valid.links.next.links k (.inr (.inl hit)),
    ok.valid.links.previous.links (-k) (.inr (.inl (BinIndex.reflected.mpr hit)))⟩

theorem retired (ok : Bound codec d c s names db) (key : k ∈ s.market.keys)
    (gone : k ∉ s.market.live) :
    ∃ path, CodeC10Cells.addressOf codec c.pool.poolAddress (column "BinPrice" .decimal k none) =
      some path ∧ StatePoint.read db path = none := by
  have absent : s.now.cache.cache k = none := by
    cases h : s.now.cache.cache k with
    | none => rfl
    | some => exact (gone ((ok.valid.members k).mp (by rw [h]; rfl))).elim
  obtain ⟨_,_,path,loc,how⟩ := CodeC10Cells.evidence (ok.cache k (.inr key))
  refine ⟨path,loc,?_⟩
  rcases how with missing|⟨_,_,_,bad,_⟩
  · exact missing.1
  · simp [price,absent] at bad

end SoraSwap.CodeC10DlmmLayout
