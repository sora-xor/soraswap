/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmLayout
import SoraSwap.DlmmCustody

/-! Each quantity defaults to zero only on proved absence. Each fee
pot is a single record with a quantity and a decimal growth factor. -/
namespace SoraSwap.CodeC10DlmmBook
open CodeC10Cells (Query Claim Holds All Trust)
open StateCell (Codec)
open StateRoot (Word)
open StatePoint (Store Proof commitment)
open CodeC10DlmmLayout (owner Names layout column compatible)
open LiquidityPosted (Manager State Ready)
open PostedHistory (Policy)
open DlmmCustody (Row view Backed)

def quantity (name : String) (k : Int) :=
  column name .quantity k (some (.quantity 0))

def pot (name : String) (k : Int) : Query :=
  ⟨⟨⟨name,some .integer,.pot⟩,0,"0",.quantity⟩,some (.integer k),some (.quantity 0)⟩

def growth (name : String) (k : Int) : Query :=
  ⟨⟨⟨name,some .integer,.pot⟩,1,"1",.decimal⟩,some (.integer k),some (.decimal 0)⟩

def fields (k : Int) (r : Row) : List Claim :=
  [⟨quantity "BinReserveBase" k,some (.quantity r.base)⟩,
   ⟨quantity "BinReserveQuote" k,some (.quantity r.quote)⟩,
   ⟨pot "BinFeePotBase" k,some (.quantity r.basePot)⟩,
   ⟨pot "BinFeePotQuote" k,some (.quantity r.quotePot)⟩,
   ⟨growth "BinFeePotBase" k,some (.decimal r.baseGrowth)⟩,
   ⟨growth "BinFeePotQuote" k,some (.decimal r.quoteGrowth)⟩,
   ⟨quantity "BinShareSupply" k,some (.quantity r.total)⟩]

variable {n : Nat} {c : Manager n} {s z : State n} {k : Int}
    {d : Policy n} {names : Names} {codec : Codec} {db : Store} {ps : List Proof}
    {addr : String} {r t : Row}

def book (s : State n) :=
  s.market.keys.flatMap fun k => fields k (view s k)

def claims (c : Manager n) (s : State n) (names : Names) :=
  layout c s names ++ book s

def check (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (names : Names) (root : Word) (ps : List Proof) :=
  compatible d c s names &&
    CodeC10Cells.check codec owner c.pool.poolAddress root (claims c s names) ps

def Stored (codec : Codec) (addr : String) (db : Store) (k : Int) (r : Row) :=
  All codec owner addr db (fields k r)

structure Bound (codec : Codec) (d : Policy n) (c : Manager n) (s : State n)
    (names : Names) (db : Store) : Prop where
  config : CodeC10DlmmLayout.Bound codec d c s names db
  each : ∀ k ∈ s.market.keys, Stored codec c.pool.poolAddress db k (view s k)
  custody : Backed c s (s.market.keys.map (view s))

theorem authenticated (ready : Ready c s) (trust : Trust db ps)
    (ok : check codec d c s names (commitment db) ps = true) :
    Bound codec d c s names db ∧
    ps.map Proof.path = CodeC10Cells.paths codec c.pool.poolAddress (claims c s names) ∧
    (ps.map Proof.path).Nodup := by
  obtain ⟨settings,points⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨paths,distinct,all⟩ := CodeC10Cells.bound trust points
  obtain ⟨config,data⟩ := CodeC10Cells.append.mp all
  refine ⟨⟨CodeC10DlmmLayout.bound ready settings config,?_,
    DlmmCustody.custody ready ((DlmmCustody.aligned_iff ready).mpr rfl)⟩,paths,distinct⟩
  exact fun k mem _ hit => data _ (List.mem_flatMap.mpr ⟨k,mem,hit⟩)

theorem unique (one : Stored codec addr db k r) (two : Stored codec addr db k t) : r = t := by
  simp only [Stored,All,fields,List.forall_mem_cons] at one two
  obtain ⟨a,b,g,h,p,q,u,_⟩ := one
  obtain ⟨a',b',g',h',p',q',u',_⟩ := two
  have equal := And.intro (CodeC10Cells.unique a a') (And.intro (CodeC10Cells.unique b b')
    (And.intro (CodeC10Cells.unique g g') (And.intro (CodeC10Cells.unique h h')
      (And.intro (CodeC10Cells.unique p p') (And.intro (CodeC10Cells.unique q q')
        (CodeC10Cells.unique u u'))))))
  cases r
  cases t
  simp at equal
  simp
  omega

theorem recognized (ok : Bound codec d c s names db) (key : k ∈ s.market.keys)
    (seen : Stored codec c.pool.poolAddress db k r) :
    r = view s k ∧ DlmmCustody.Funded s k r := by
  have eq := unique seen (ok.each k key)
  obtain ⟨i,hit⟩ := List.getElem?_of_mem key
  obtain ⟨x,slot,safe⟩ := ok.custody.each i k hit
  rw [List.getElem?_map,hit] at slot
  cases Option.some.inj slot
  exact ⟨eq,eq.symm ▸ safe⟩

theorem ledger (ok : Bound codec d c s names db)
    {rows : List Row} (ordered : DlmmCustody.Forall₂
      (Stored codec c.pool.poolAddress db) s.market.keys rows) :
    Backed c s rows := by
  have restore {keys : List Int} {rs : List Row}
      (entries : DlmmCustody.Forall₂ (Stored codec c.pool.poolAddress db) keys rs)
      (part : ∀ k ∈ keys, k ∈ s.market.keys) : rs = keys.map (view s) := by
    induction entries with
    | nil => rfl
    | cons head _ ih =>
      have eq := unique head (ok.each _ (part _ List.mem_cons_self))
      rw [List.map_cons,eq,ih (fun k mem => part k (List.mem_cons_of_mem _ mem))]
  rw [restore ordered fun _ mem => mem]
  exact ok.custody

theorem fixed {d' : Policy n} {names' : Names}
    (left : Bound codec d c s names db) (right : Bound codec d' c z names' db)
    (old : k ∈ s.market.keys) (new : k ∈ z.market.keys) :
    view s k = view z k ∧ s.now.cache.cache k = z.now.cache.cache k := by
  refine ⟨unique (left.each k old) (right.each k new),?_⟩
  have one := left.config.cache k (.inr old)
  have two := right.config.cache k (.inr new)
  unfold CodeC10DlmmLayout.price at one two
  have eq := CodeC10Cells.unique one two
  cases h : s.now.cache.cache k <;> cases g : z.now.cache.cache k <;> simp [h,g] at eq ⊢
  omega

theorem collateral (ok : Bound codec d c s names db) (side : Bool) :
    let a := c.pool.market.asset side
    let initial := c.pool.market.initial.balance a c.pool.market.vault
    let rows := s.market.keys.map (view s)
    let held := s.ledger.balance a c.pool.market.vault
    (∀ k ∈ s.market.keys, Stored codec c.pool.poolAddress db k (view s k)) ∧
    held = initial + DlmmCustody.reserves rows side + DlmmCustody.pots rows side ∧
    ∀ tick, 0 < tick → initial + DlmmCustody.reserves rows side +
      DlmmCustody.claims s s.market.keys rows side tick ≤ held := by
  refine ⟨ok.each,(ok.custody.vault side).1,?_⟩
  intro tick pos
  exact Nat.le_trans (Nat.add_le_add_left ((ok.custody.funding side).2 tick pos) _)
    (Nat.le_of_eq (ok.custody.vault side).1.symm)

end SoraSwap.CodeC10DlmmBook
