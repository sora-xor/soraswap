/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmCustody
import SoraSwap.DlmmPayment

/-! Reconcile an LP edit with the projected bin at each endpoint.
The other bins keep their entire inventory. The other slots of
each position book stay fixed even when the operation retires a bin. -/
namespace SoraSwap.DlmmEdit
open LiquidityPosted (Manager State Change Pick Ready Effect request)
open Liquidity (Side Terms)
open Liquidity.Projection (deposit remove claim withdraw collectPair)
open LiquidityHistory (lookup)
open DlmmCustody (Row view)
open AuctionSettlement (Paid Frame)
open BinFees (scale settle payout)

def row (b q : Side) : Row :=
  ⟨b.reserve,q.reserve,b.pot,q.pot,b.growth,q.growth,b.total⟩

def held (r : Row) (side : Bool) := r.reserve side + r.pot side

def Neighbors (b t : Side) := t.left = b.left ∧ t.right = b.right

def Added (b t : Side) (amount fee minted : Nat) :=
  fee ≤ amount ∧ t.reserve + fee = b.reserve + amount ∧
  t.pot = b.pot + fee ∧ t.growth = b.growth + fee * scale / b.total ∧
  t.total = b.total + minted ∧
  t.current.shares = b.current.shares + minted ∧ t.current.debt = t.growth ∧
  t.current.credit = (settle t.growth b.current).credit ∧
  BinLedger.held t.bin = BinLedger.held b.bin + amount ∧ Neighbors b t

def Removed (b t : Side) (shares tick amount : Nat) :=
  let dust := if shares = b.total then b.reserve - amount else 0
  amount = Pricing.down (b.reserve * shares) b.total tick ∧
  dust < tick ∧ t.reserve + amount + dust = b.reserve ∧
  t.pot = b.pot + dust ∧ t.growth = b.growth ∧
  t.total + shares = b.total ∧ t.current.shares + shares = b.current.shares ∧
  t.current.debt = b.growth ∧ t.current.credit = (settle b.growth b.current).credit + dust ∧
  (shares = b.total → t.reserve = 0) ∧
  BinLedger.held t.bin + amount = BinLedger.held b.bin ∧ Neighbors b t

def Collected (b t : Side) (tick amount combined : Nat) :=
  amount = payout b.growth tick b.current ∧
  t.reserve = b.reserve ∧ t.pot + amount = b.pot ∧ t.growth = b.growth ∧ t.total = b.total ∧
  t.current = (if combined = 0 then b.current else BinFees.collect b.growth tick b.current) ∧
  BinLedger.held t.bin + amount = BinLedger.held b.bin ∧ Neighbors b t

private theorem added {b : Side} {amount fee minted : Nat} (bound : fee ≤ amount) :
    Added b (deposit b amount fee minted) amount fee minted := by
  refine ⟨bound,?_,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl⟩
  · simp only [deposit]
    omega
  · simp only [deposit,BinFees.replace,Nat.add_zero]
  · simp only [BinLedger.held,Side.bin,deposit]
    omega

private theorem removed {b : Side} {shares tick : Nat} (safe : BinLedger.Valid b.bin)
    (pos : 0 < shares) (own : shares ≤ b.current.shares) (positive : 0 < tick) :
    Removed b (remove b shares tick).1 shares tick (remove b shares tick).2 := by
  obtain ⟨_,paid,total,current,_,bound,_,_,last⟩ := Liquidity.removed safe pos own positive
  refine ⟨rfl,?_,?_,rfl,rfl,total,current,rfl,rfl,fun eq => (last eq).1,paid,rfl,rfl⟩
  · split
    · rename_i eq
      exact (last eq).2.1
    · exact positive
  · simp only [remove] at bound ⊢
    split <;> omega

private theorem collected {b q : Side} {tb tq : Nat} {x y : Side × Nat}
    (pair : collectPair b q tb tq = (x,y))
    (base : BinLedger.held x.1.bin + x.2 = BinLedger.held b.bin)
    (quote : BinLedger.held y.1.bin + y.2 = BinLedger.held q.bin) :
    Collected b x.1 tb x.2 (x.2+y.2) ∧ Collected q y.1 tq y.2 (x.2+y.2) := by
  unfold collectPair at pair
  dsimp only at pair
  split at pair
  · rename_i zero
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    exact ⟨⟨zero.1.symm,rfl,rfl,rfl,rfl,rfl,base,rfl,rfl⟩,
      ⟨zero.2.symm,rfl,rfl,rfl,rfl,rfl,quote,rfl,rfl⟩⟩
  · rename_i active
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair
    have nonzero : (claim b tb).2 + (claim q tq).2 ≠ 0 := by omega
    refine ⟨⟨rfl,rfl,?_,rfl,rfl,by rw [ite_eq_right nonzero]; rfl,base,rfl,rfl⟩,
      ⟨rfl,rfl,?_,rfl,rfl,by rw [ite_eq_right nonzero]; rfl,quote,rfl,rfl⟩⟩
    · simp only [BinLedger.held,Side.bin,claim] at base ⊢
      omega
    · simp only [BinLedger.held,Side.bin,claim] at quote ⊢
      omega

variable {n : Nat} {c : Manager n} {s z : State n} {actor : Fin n} {raw : String}
  {action : Change} {p : Pick c s actor raw action} {ops : List (Ledger.Op n)} {b q : Side}

inductive Rules (p : Pick c s actor raw action) (z : State n) (b q : Side) : Prop where
  | add {x y minimum price : Nat} {launch : Bool} {t : Terms}
      (kind : action = .add p.key x y minimum launch)
      (cached : z.now.cache.cache p.key = some price)
      (terms : Liquidity.Admitted (request c p.state p.key x y minimum price)
        p.base.reserve p.quote.reserve p.base.total t)
      (single : t.fb = 0 ∨ t.fq = 0)
      (initial : p.base.total = 0 → t.fb = 0 ∧ t.fq = 0)
      (left : Added p.base b x t.fb t.minted) (right : Added p.quote q y t.fq t.minted)
      (base : Paid s.ledger z.ledger actor s.market.vault (s.market.asset true) x)
      (quote : Paid s.ledger z.ledger actor s.market.vault (s.market.asset false) y) :
      Rules p z b q
  | remove {shares x y : Nat} (kind : action = .remove shares) (positive : 0 < shares)
      (left : Removed p.base b shares c.cfg.baseTick x)
      (right : Removed p.quote q shares c.cfg.quoteTick y)
      (base : Paid s.ledger z.ledger s.market.vault actor (s.market.asset true) x)
      (quote : Paid s.ledger z.ledger s.market.vault actor (s.market.asset false) y) :
      Rules p z b q
  | collect {x y : Nat} (kind : action = .collect)
      (left : Collected p.base b c.cfg.baseTick x (x+y))
      (right : Collected p.quote q c.cfg.quoteTick y (x+y))
      (base : Paid s.ledger z.ledger s.market.vault actor (s.market.asset true) x)
      (quote : Paid s.ledger z.ledger s.market.vault actor (s.market.asset false) y) :
      Rules p z b q

/-- The net change of this bin alone is exactly the vault change. It
cancels the actor change on the same asset. Other wallets keep their funds. -/
def Balanced (s z : Ledger.State n) (a : Ledger.Asset) (who vault : Fin n) (initial final : Nat) :=
  final + s.balance a vault = initial + z.balance a vault ∧
  final + z.balance a who = initial + s.balance a who ∧
  ∀ w, w ≠ who → w ≠ vault → z.balance a w = s.balance a w

private theorem incoming {u v : Ledger.State n} {a : Ledger.Asset} {who vault : Fin n}
    {initial final x : Nat} (paid : Paid u v who vault a x) (balance : final = initial + x) :
    Balanced u v a who vault initial final := by
  obtain ⟨spent,got,untouched⟩ := paid
  exact ⟨by omega,by omega,untouched⟩

private theorem outgoing {u v : Ledger.State n} {a : Ledger.Asset} {who vault : Fin n}
    {initial final x : Nat} (paid : Paid u v vault who a x) (balance : final + x = initial) :
    Balanced u v a who vault initial final := by
  obtain ⟨spent,got,untouched⟩ := paid
  exact ⟨by omega,by omega,fun w outside other => untouched w other outside⟩

theorem accounts (h : Rules p z b q) :
    Neighbors p.base b ∧ Neighbors p.quote q ∧
    ∀ side, Balanced s.ledger z.ledger (s.market.asset side) actor s.market.vault
      (held (row p.base p.quote) side) (held (row b q) side) := by
  cases h with
  | add _ _ _ _ _ l r x y =>
    obtain ⟨_,_,_,_,_,_,_,_,left,lb⟩ := l
    obtain ⟨_,_,_,_,_,_,_,_,right,rq⟩ := r
    refine ⟨lb,rq,?_⟩
    intro side
    cases side
    · exact incoming y right
    · exact incoming x left
  | remove _ _ l r x y =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,left,lb⟩ := l
    obtain ⟨_,_,_,_,_,_,_,_,_,_,right,rq⟩ := r
    refine ⟨lb,rq,?_⟩
    intro side
    cases side
    · exact outgoing y right
    · exact outgoing x left
  | collect _ l r x y =>
    obtain ⟨_,_,_,_,_,_,left,lb⟩ := l
    obtain ⟨_,_,_,_,_,_,right,rq⟩ := r
    refine ⟨lb,rq,?_⟩
    intro side
    cases side
    · exact outgoing y right
    · exact outgoing x left

theorem edited (ready : Ready c s) (effect : Effect p ops z) :
    Frame s.ledger z.ledger (s.market.asset true) (s.market.asset false) ∧
    ∃ (b q : Side), z.now.inventory p.key true = b.bin ∧ z.now.inventory p.key false = q.bin ∧
      Rules p z b q := by
  have safe := (LiquidityHistory.preserved (p.history ready.2)).sound
  have backed := LiquidityHistory.backed safe p.row
  rw [p.previous] at backed
  cases effect with
  | @add x y m price launch idx t after kind call terms sized order run =>
    rw [order] at run
    have market := (LiquidityHistory.deposit_terms safe _ call).1
    have input := Liquidity.admission terms
    obtain ⟨leB,leQ,_,_,side,first,_⟩ := Liquidity.charges market input
    obtain ⟨_,_,_,base,quote,frame⟩ :=
      Liquidity.added backed market p.outside s.market.distinct terms run
    refine ⟨frame,deposit p.base x t.fb t.minted,deposit p.quote y t.fq t.minted,
      ?_,?_,.add kind call.price input side (fun zero => ⟨(first zero).1,(first zero).2.1⟩)
        (added leB) (added leQ) base quote⟩ <;>
      simp [LiquidityHistory.posted,LiquidityHistory.store]
  | @remove shares idx x y after kind index outputs order run =>
    rw [order] at run
    obtain ⟨⟨_,_,_,base,quote,frame⟩,_⟩ := Liquidity.withdrawn backed p.outside.symm
      s.market.distinct c.cfg.basePositive c.cfg.quotePositive outputs run
    unfold withdraw at outputs
    dsimp only at outputs
    split at outputs
    · rename_i guard
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj outputs)
      have own := guard.2.1
      have other : shares ≤ p.quote.current.shares := backed.position ▸ own
      refine ⟨frame,(remove p.base shares c.cfg.baseTick).1,(remove p.quote shares c.cfg.quoteTick).1,
        ?_,?_,.remove kind guard.1 (removed backed.baseValid guard.1 own c.cfg.basePositive)
          (removed backed.quoteValid guard.1 other c.cfg.quotePositive) base quote⟩ <;>
        simp [LiquidityHistory.posted,LiquidityHistory.store]
    · contradiction
  | @collect x y after kind outputs order run =>
    rw [order] at run
    obtain ⟨⟨_,left,right,base,quote,frame⟩,_⟩ := Liquidity.collected backed p.outside.symm
      s.market.distinct c.cfg.basePositive c.cfg.quotePositive outputs run
    obtain ⟨first,second⟩ := collected outputs left right
    refine ⟨frame,x.1,y.1,?_,?_,.collect kind first second base quote⟩ <;>
      simp [LiquidityHistory.posted,LiquidityHistory.store]

/-- Staging an empty position only extends the position lists. -/
theorem opening (p : Pick c s actor raw action) :
    view s p.key = row p.base p.quote := by
  have staged : view s p.key = view ⟨s.market,p.state⟩ p.key := by
    rcases p.staged with old | ⟨_,_,fresh⟩
    · rw [old]
    · simp [view,fresh,LiquidityHistory.fresh,LiquidityHistory.posted,
        LiquidityHistory.store,LiquidityHistory.register]
  rw [staged]
  simp [view,p.row.base,p.row.quote,Side.bin,row]

theorem untouched (effect : Effect p ops z) (j : Int) (other : j ≠ p.key) :
    z.now.inventory j = s.now.inventory j := by
  funext side
  have staged : p.state.inventory j side = s.now.inventory j side := by
    rcases p.staged with old | ⟨_,_,fresh⟩
    · rw [old]
    · simp [fresh,LiquidityHistory.fresh,LiquidityHistory.posted,LiquidityHistory.store,other]
  cases effect <;> simp [LiquidityHistory.posted,LiquidityHistory.store,other,staged]

private theorem neighbors {t : Side} {i : Nat} (same : Neighbors b t)
    (away : i ≠ b.right.length) :
    t.bin.positions.reverse[i]? = b.bin.positions.reverse[i]? := by
  simp only [Side.bin,same.1,same.2,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.cons_append,List.nil_append]
  by_cases lt : i < b.right.reverse.length
  · rw [List.getElem?_append_left lt,List.getElem?_append_left lt]
  · rw [List.getElem?_append_right (Nat.le_of_not_gt lt),
      List.getElem?_append_right (Nat.le_of_not_gt lt)]
    cases eq : i - b.right.reverse.length with
    | zero => rw [List.length_reverse] at eq lt; omega
    | succ => rfl

private theorem appended {ps : BinFees.Book} {i : Nat} (away : i ≠ ps.length) :
    (ps ++ [⟨0,0,0⟩])[i]? = ps[i]? := by
  by_cases lt : i < ps.length
  · exact List.getElem?_append_left lt
  rw [List.getElem?_eq_none_iff.mpr (by simp; omega),List.getElem?_eq_none_iff.mpr (by omega)]

private theorem staged (ready : Ready c s) (p : Pick c s actor raw action) {i : Nat}
    (away : i ≠ p.slot) (side : Bool) :
    lookup p.state p.key side i = lookup s.now p.key side i := by
  rcases p.staged with old | ⟨_,last,fresh⟩
  · rw [old]
  have size : p.slot = (s.now.inventory p.key side).positions.reverse.length := by
    rw [last,List.length_reverse]
    cases side
    · have h := ((LiquidityHistory.preserved ready.2).sound.paired p.key p.row.key).positions
      simpa only [List.length_map] using congrArg List.length h
    · rfl
  rw [size] at away
  cases side <;> simp only [lookup,fresh,LiquidityHistory.fresh,LiquidityHistory.posted,
    LiquidityHistory.store,LiquidityHistory.register,Bool.false_eq_true,ite_true,ite_false,
    List.reverse_cons] <;>
    exact appended away

structure Changes (p : Pick c s actor raw action) (z : State n) : Prop where
  keys : z.market.keys = s.market.keys
  inventory : ∀ j, j ≠ p.key → z.now.inventory j = s.now.inventory j
  other : ∀ j, j ≠ p.key → view z j = view s j
  positions : ∀ i, i ≠ p.slot → ∀ side,
    lookup z.now p.key side i = lookup s.now p.key side i
  supply : z.ledger.supply = s.ledger.supply
  unrelated : ∀ a, a ≠ s.market.asset true → a ≠ s.market.asset false →
    z.ledger.balance a = s.ledger.balance a
  opening : view s p.key = row p.base p.quote
  movement : ∀ side, Balanced s.ledger z.ledger (s.market.asset side) actor s.market.vault
    (held (view s p.key) side) (held (view z p.key) side)
  closing : ∃ b q, view z p.key = row b q ∧
    z.now.inventory p.key true = b.bin ∧ z.now.inventory p.key false = q.bin ∧
    lookup z.now p.key true p.slot = some b.current ∧
    lookup z.now p.key false p.slot = some q.current ∧ Rules p z b q

theorem changes (ready : Ready c s) (effect : Effect p ops z) :
    Changes p z := by
  obtain ⟨frame,b,q,base,quote,rules⟩ := edited ready effect
  obtain ⟨left,right,pay⟩ := accounts rules
  have keys := (LiquidityHistory.preserved (effect.history ready.2)).keys.trans
    (LiquidityHistory.preserved ready.2).keys.symm
  have pos : LiquidityHistory.Row z.market z.now p.key b q :=
    ⟨by rw [keys]; exact p.row.key,base,quote,by rw [left.2,right.2,p.row.slot]⟩
  have closing : view z p.key = row b q := by
    simp [view,base,quote,Side.bin,row]
  obtain ⟨baseSlot,quoteSlot⟩ := LiquidityHistory.select pos
  rw [left.2,p.index] at baseSlot quoteSlot
  refine ⟨keys,untouched effect,?_,?_,funext frame.1,frame.2,opening p,?_,
    b,q,closing,base,quote,baseSlot,quoteSlot,rules⟩
  · intro j other
    simp [view,untouched effect j other]
  · intro i away side
    rw [← staged ready p away side]
    cases side
    · rw [lookup,lookup,quote,p.row.quote]
      exact neighbors right (by rw [← p.row.slot,p.index]; exact away)
    · rw [lookup,lookup,base,p.row.base]
      exact neighbors left (by rw [p.index]; exact away)
  · intro side
    rw [opening p,closing]
    exact pay side

/-- A different name accepts exactly the same position record across
this edit, including absence and aliases of its owner. The caller
supplies any authentication of the underlying bytes. -/
theorem otherNames (run : Changes p z) {name : String} (outside : name ≠ raw)
    (account : String → Option (Fin n)) (record : Option (List AssetValues.Value)) :
    DlmmPosition.check account c z name record = DlmmPosition.check account c s name record := by
  cases h : c.identify name with
  | none => simp [DlmmPosition.check,h]
  | some pair =>
    obtain ⟨k,i⟩ := pair
    have same (side : Bool) : lookup z.now k side i = lookup s.now k side i := by
      by_cases key : k = p.key
      · subst k
        refine run.positions i (fun slot => outside ?_) side
        rw [← c.inverse _ _ _ h,slot]
        exact c.inverse _ _ _ p.located
      · simp [lookup,run.inventory _ key]
    cases record <;> simp [DlmmPosition.check,h,run.keys,DlmmPosition.compareSlot,same]

end SoraSwap.DlmmEdit
