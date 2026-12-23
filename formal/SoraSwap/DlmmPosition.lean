/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AmountMarket
import SoraSwap.LiquidityPostedExamples
import SoraSwap.StateLayout

/-! Compare a projected Positions record with both sides of a modeled
position. The caller authenticates the key, absence or record bytes and
the account resolver. Slots count from the right of each book, including
retired positions that no longer hold shares. -/
namespace SoraSwap.DlmmPosition
open AssetValues (Value)
open LiquidityPosted (Manager State)
open LiquidityHistory (lookup)
open BinFees (Position)
open StateRecord (Shape)

/-- Growth checkpoints and all quantities already count 10⁻²⁸ units.
Only the debt fields use signed decimal encoding. Stored credits have
not yet been rounded down to the asset's transfer tick. -/
def values (owner : String) (bin : Int) (base quote : Position) : List Value :=
  [.account owner,.integer bin,.quantity base.shares,
   .decimal (.ofNat base.debt),.decimal (.ofNat quote.debt),
   .quantity base.credit,.quantity quote.credit]

theorem layout (owner : String) (bin : Int) (base quote : Position) :
    ⟨"Positions",some .name,.position⟩ ∈ StateLayout.fields "dlmm.dlmm_pool" ∧
    Shape.position.fields = [("owner",.account),("bin",.integer),("shares",.quantity),
      ("debt_base",.decimal),("debt_quote",.decimal),
      ("credit_base",.quantity),("credit_quote",.quantity)] ∧
    (values owner bin base quote).map Value.kind = Shape.position.fields.map Prod.snd ∧
    BinFees.scale = 10^28 :=
  ⟨by decide +kernel,rfl,rfl,BinFees.scale_value⟩

def literal : List Value → Option String
  | .account a :: _ => some a
  | _ => none

variable {n : Nat}

def compareSlot (account : String → Option (Fin n)) (c : Manager n) (s : State n)
    (k : Int) (i : Nat) : Option (List Value) → Bool
  | none => (lookup s.now k true i).isNone && (lookup s.now k false i).isNone
  | some vs =>
    (lookup s.now k true i).any fun b =>
    (lookup s.now k false i).any fun q =>
    (literal vs).any fun a =>
      decide (account a = some (c.cfg.owner k i) ∧ b.shares = q.shares ∧ vs = values a k b q)

def check (account : String → Option (Fin n)) (c : Manager n) (s : State n)
    (raw : String) (record : Option (List Value)) : Bool :=
  (c.identify raw).any fun (k,i) =>
    decide (k ∈ s.market.keys) && compareSlot account c s k i record

def Slots (account : String → Option (Fin n)) (c : Manager n) (s : State n)
    (k : Int) (i : Nat) : Option (List Value) → Prop
  | none => lookup s.now k true i = none ∧ lookup s.now k false i = none
  | some vs => ∃ b q a, lookup s.now k true i = some b ∧ lookup s.now k false i = some q ∧
      account a = some (c.cfg.owner k i) ∧ b.shares = q.shares ∧ vs = values a k b q

def Aligned (account : String → Option (Fin n)) (c : Manager n) (s : State n)
    (raw : String) (record : Option (List Value)) :=
  ∃ k i, c.identify raw = some (k,i) ∧ c.name k i = raw ∧ k ∈ s.market.keys ∧
    Slots account c s k i record

variable {account : String → Option (Fin n)} {c : Manager n} {s : State n}
  {raw : String} {record other : Option (List Value)} {vs : List Value} {k : Int} {i : Nat}

theorem slot :
    compareSlot account c s k i record = true ↔ Slots account c s k i record := by
  cases record with
  | none => simp only [compareSlot,Slots,Bool.and_eq_true,Option.isNone_iff_eq_none]
  | some xs =>
    simp only [compareSlot,Slots,Option.any_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨b,left,q,right,a,_,owner,same,stored⟩
      exact ⟨b,q,a,left,right,owner,same,stored⟩
    · rintro ⟨b,q,a,left,right,owner,same,rfl⟩
      exact ⟨b,left,q,right,a,rfl,owner,same,rfl⟩

theorem checked :
    check account c s raw record = true ↔ Aligned account c s raw record := by
  simp only [check,Option.any_eq_true,Prod.exists,Bool.and_eq_true,decide_eq_true_eq,slot]
  constructor
  · rintro ⟨k,i,id,key,rows⟩
    exact ⟨k,i,id,c.inverse raw k i id,key,rows⟩
  · rintro ⟨k,i,id,_,key,rows⟩
    exact ⟨k,i,id,key,rows⟩

theorem present :
    check account c s raw (some vs) = true ↔
    ∃ k i, c.identify raw = some (k,i) ∧ c.name k i = raw ∧ k ∈ s.market.keys ∧
      ∃ b q a, lookup s.now k true i = some b ∧ lookup s.now k false i = some q ∧
        account a = some (c.cfg.owner k i) ∧ b.shares = q.shares ∧ vs = values a k b q :=
  checked

theorem absent :
    check account c s raw none = true ↔
    ∃ k i, c.identify raw = some (k,i) ∧ c.name k i = raw ∧ k ∈ s.market.keys ∧
      lookup s.now k true i = none ∧ lookup s.now k false i = none :=
  checked

/-- For a given name and state the only permissible variation is the
spelling of two account identifiers resolved to the same owner. -/
theorem unique (first : check account c s raw record = true)
    (second : check account c s raw other = true) :
    (record = none ∧ other = none) ∨
    ∃ a a' who rest, account a = some who ∧ account a' = some who ∧
      record = some (.account a :: rest) ∧ other = some (.account a' :: rest) := by
  obtain ⟨k,i,id,_,_,left⟩ := checked.mp first
  obtain ⟨k',i',id',_,_,right⟩ := checked.mp second
  cases Option.some.inj (id.symm.trans id')
  cases record <;> cases other <;> simp only [Slots] at left right
  · exact .inl ⟨rfl,rfl⟩
  · obtain ⟨_,_,_,found,_⟩ := right
    rw [left.1] at found
    contradiction
  · obtain ⟨_,_,_,found,_⟩ := left
    rw [right.1] at found
    contradiction
  · obtain ⟨b,q,a,base,quote,owner,_,rfl⟩ := left
    obtain ⟨b',q',a',base',quote',owner',_,rfl⟩ := right
    cases Option.some.inj (base.symm.trans base')
    cases Option.some.inj (quote.symm.trans quote')
    exact .inr ⟨a,a',_,_,owner,owner',rfl,rfl⟩

theorem uniqueText (canonical : ∀ a a' w, account a = some w → account a' = some w → a = a')
    (first : check account c s raw record = true) (second : check account c s raw other = true) :
    record = other := by
  rcases unique first second with ⟨rfl,rfl⟩ | ⟨a,b,w,_,left,right,rfl,rfl⟩
  · rfl
  · rw [canonical a b w left right]

/-- Bind a present cell to exactly the rows and authority used in the
next position operation. A fresh slot could not have a present cell. -/
theorem selected {actor : Fin n} {action : LiquidityPosted.Change}
    (p : LiquidityPosted.Pick c s actor raw action) (ok : check account c s raw (some vs) = true) :
    p.state = s.now ∧ p.base.current.shares = p.quote.current.shares ∧
    ∃ a, account a = some actor ∧ vs = values a p.key p.base.current p.quote.current := by
  obtain ⟨k,i,loc,_,_,b,q,a,left,right,owner,shares,stored⟩ := present.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.located.symm.trans loc))
  have old : p.state = s.now := by
    rcases p.staged with old | ⟨_,last,_⟩
    · exact old
    · have bound := (List.getElem?_eq_some_iff.mp left).choose
      rw [List.length_reverse,last] at bound
      exact (Nat.lt_irrefl _ bound).elim
  obtain ⟨base,quote⟩ := LiquidityHistory.select p.row
  rw [p.index,old,left] at base
  rw [p.index,old,right] at quote
  rw [p.owner] at owner
  rw [Option.some.inj base,Option.some.inj quote] at shares stored
  exact ⟨old,shares,a,owner,stored⟩

theorem fresh {actor : Fin n} {action : LiquidityPosted.Change}
    (p : LiquidityPosted.Pick c s actor raw action) (ok : check account c s raw none = true) :
    action.creates = true ∧ p.slot = (s.now.inventory p.key true).positions.length ∧
    p.state = LiquidityHistory.fresh s.now p.key := by
  obtain ⟨k,i,loc,_,_,left,_⟩ := absent.mp ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.located.symm.trans loc))
  apply p.staged.resolve_left
  intro old
  have base := (LiquidityHistory.select p.row).1
  rw [p.index,old,left] at base
  contradiction

/-- In a reachable book each position checkpoint precedes or equals
the accumulated growth. The subtraction used in settlement is exact. -/
theorem checkpoint {growth pot : Nat} {book : BinFees.Book}
    (run : BinFees.Reachable growth pot book) :
    ∀ p ∈ book, p.debt ≤ growth := by
  induction run with
  | empty => simp
  | register _ ih =>
    intro p mem
    rcases List.mem_cons.mp mem with rfl | seen
    · exact Nat.zero_le _
    · exact ih p seen
  | credit _ _ _ ih =>
    intro p mem
    exact Nat.le_trans (ih p mem) (Nat.le_add_right _ _)
  | change _ _ _ ih | claim _ _ ih =>
    intro p mem
    simp only [List.mem_append,List.mem_cons] at mem
    rcases mem with left | rfl | right
    · exact ih p (List.mem_append.mpr (.inl left))
    · exact Nat.le_refl _
    · exact ih p (List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr right))))

/-- Show that the amount verifier and the fee ledger compute the same
payment. Accrual floors at 28 places before flooring to the asset tick. -/
theorem collectible {p : Position} {d : Bool} {tick : Nat}
    (ready : LiquidityPosted.Ready c s) (key : k ∈ s.market.keys)
    (hit : lookup s.now k d i = some p) (positive : 0 < tick) :
    let bin := s.now.inventory k d
    AmountMarket.collect p.shares p.credit p.debt bin.growth bin.pot tick =
      some (BinFees.payout bin.growth tick p) := by
  let bin := s.now.inventory k d
  have safe := (LiquidityHistory.preserved ready.2).sound
  have valid : BinLedger.Valid bin :=
    (BinLedger.custody (safe.accounts d)).1 _
      (List.mem_map_of_mem (f := fun j => s.now.inventory j d) key)
  have mem : p ∈ bin.positions := List.mem_reverse.mp (List.mem_of_getElem? hit)
  have bound := checkpoint valid.covered p mem
  obtain ⟨l,r,split⟩ := List.mem_iff_append.mp mem
  have run := valid.covered
  rw [split] at run
  have cash := BinFees.claim_funded run positive
  dsimp only [bin] at cash bound ⊢
  simp only [BinFees.payout,BinFees.settle,BinFees.scale_value] at cash ⊢
  simp only [AmountMarket.collect,bound,cash,ite_true]

/-- Both available fees computed from a decoded record, including
the owner's stored credit, equal the ledger payouts on the same slot. -/
theorem fees {who : String} {shares cb cq : Nat} {db dq : Int}
    (ready : LiquidityPosted.Ready c s)
    (ok : check account c s raw (some [.account who,.integer k,.quantity shares,
      .decimal db,.decimal dq,.quantity cb,.quantity cq]) = true) :
    let b := s.now.inventory k true
    let q := s.now.inventory k false
    ∃ i pb pq, c.identify raw = some (k,i) ∧ account who = some (c.cfg.owner k i) ∧
      lookup s.now k true i = some pb ∧ lookup s.now k false i = some pq ∧
      0 ≤ db ∧ 0 ≤ dq ∧
      AmountMarket.collect shares cb db.toNat b.growth b.pot c.cfg.baseTick =
        some (BinFees.payout b.growth c.cfg.baseTick pb) ∧
      AmountMarket.collect shares cq dq.toNat q.growth q.pot c.cfg.quoteTick =
        some (BinFees.payout q.growth c.cfg.quoteTick pq) := by
  obtain ⟨bin,i,id,_,key,pb,pq,a,left,right,owner,same,equal⟩ := present.mp ok
  simp only [values,List.cons.injEq,Value.account.injEq,Value.integer.injEq,
    Value.quantity.injEq,Value.decimal.injEq] at equal
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,_⟩ := equal
  refine ⟨i,pb,pq,id,owner,left,right,Int.natCast_nonneg _,Int.natCast_nonneg _,?_,?_⟩
  · exact collectible ready key left c.cfg.basePositive
  · rw [same]
    exact collectible ready key right c.cfg.quotePositive

open AssetPermitExamples (resolve)
open LiquidityPostedExamples (manager start funded paid unit)

set_option maxRecDepth 4096 in
theorem lifecycle :
    check resolve.account manager start "position" none = true ∧
    check resolve.account manager funded "position"
      (some [.account "alice",.integer 5,.quantity (6 * unit),
        .decimal 0,.decimal 0,.quantity 0,.quantity 0]) = true ∧
    check resolve.account manager funded "position" none = false ∧
    check resolve.account manager funded "position"
      (some [.account "vault",.integer 5,.quantity (6 * unit),
        .decimal 0,.decimal 0,.quantity 0,.quantity 0]) = false ∧
    check resolve.account manager paid "position" none = false ∧
    check resolve.account manager paid "position"
      (some [.account "alice",.integer 5,.quantity 0,
        .decimal 0,.decimal 0,.quantity 0,.quantity 0]) = true := by
  simp only [paid,LiquidityPostedExamples.withdrawn,Liquidity.Projection.remove,
    BinFees.replace,BinFees.settle,BinFees.scale_value]
  decide +kernel

/-- Synthetic asymmetric fields distinguish decimal debt from quantity
credit. Each fractional credit lies below the corresponding transfer tick. -/
theorem precision :
    let bins := fun (_ : Int) (base : Bool) =>
      if base then ({LiquidityPostedExamples.bin 0 with positions := [⟨6 * unit,12,34⟩]})
      else ({LiquidityPostedExamples.bin 0 with positions := [⟨6 * unit,56,78⟩]})
    let state := {funded with now := {funded.now with inventory := bins}}
    check resolve.account manager state "position"
      (some [.account "alice",.integer 5,.quantity (6 * unit),
        .decimal 12,.decimal 56,.quantity 34,.quantity 78]) = true ∧
    check resolve.account manager state "position"
      (some [.account "alice",.integer 5,.quantity (6 * unit),
        .decimal 56,.decimal 12,.quantity 34,.quantity 78]) = false ∧
    check resolve.account manager state "position"
      (some [.account "alice",.integer 5,.quantity (6 * unit),
        .decimal 12,.decimal 56,.quantity 0,.quantity 0]) = false ∧
    check resolve.account manager state "position"
      (some [.account "alice",.integer 5,.quantity (6 * unit),
        .quantity 12,.quantity 56,.quantity 34,.quantity 78]) = false := by
  decide +kernel

end SoraSwap.DlmmPosition
