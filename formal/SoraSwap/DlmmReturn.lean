/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmCash

/-! Reconstruct the numeric return independently of the result pointer.
Deposits return issued shares. Removal and collection return the sum of
two separate amounts. A swap returns the credit on its output side. -/
namespace SoraSwap.DlmmReturn
open LiquidityPosted (State Manager Ready Change Pick Effect Released legs)
open PostedHistory (Policy)
open DlmmTerms (Terms edit)
open AssetIntent (Ticket)
open Ledger (Op)
open Liquidity.Projection (withdraw collectPair)

variable {n : Nat} {c : Manager n} {s z : State n} {t : Ticket} {who : Fin n}
    {raw : String} {kind : Change} {ops : List (Op n)} {p : Pick c s who raw kind}

def gain (s z : State n) (who : Fin n) (base : Bool) :=
  let a := s.market.asset base
  z.ledger.balance a who - s.ledger.balance a who

def rise (s z : State n) (k : Int) :=
  (z.now.inventory k true).total - (s.now.inventory k true).total

def amount (c : Manager n) (s z : State n) (t : Ticket) (who : Fin n) : Terms → Option Nat
  | .swap base _ _ _ => some (gain s z who (!base))
  | .payout => some (gain s z who true + gain s z who false)
  | .deposit .. => do
    let r ← LiquidityPosted.route t.signature.root
    let (_, .add bin _ _ _ _) ← LiquidityPosted.read c t r | none
    return rise s z bin

structure Notice (n : Nat) where
  ticket : Ticket
  actor : Fin n
  terms : Terms
  result : Nat

def read (d : Policy n) (c : Manager n) (s z : State n) (t : Ticket) : Option (Notice n) := do
  let who ← d.resolve.account (d.users t.key).account
  let i ← DlmmTerms.terms d.resolve c (WriterBody.input t)
  return ⟨t,who,i,← amount c s z t who i⟩

theorem total (p : Pick c s who raw kind) :
    (s.now.inventory p.key true).total = p.base.total := by
  have h := congrArg BinLedger.Bin.total p.row.base
  rcases p.staged with e|⟨_,_,e⟩
  · rw [e] at h
    exact h
  · rw [e] at h
    simpa only [LiquidityHistory.fresh,LiquidityHistory.posted,LiquidityHistory.store,
      LiquidityHistory.register,ite_true,Liquidity.Side.bin] using h

theorem gains {x y : Liquidity.Side × Nat} (paid : Released p x y z) :
    gain s z who true = x.2 ∧ gain s z who false = y.2 := by
  obtain ⟨_,_,_,base,quote,_⟩ := paid
  unfold gain
  simp only [base.2.1,quote.2.1,Nat.add_sub_cancel_left, and_self]

/-- The two assets have separate tick and balance guarantees even if
the caller sees only one number. -/
def Receipt : {action : Change} → Pick c s who raw action → State n → List (Op n) → Nat → Prop
  | .add bin x y minimum launch, pos, after, posted, result =>
    bin = pos.key ∧ (launch = true ↔ raw = LiquidityPosted.reserved) ∧
    (launch = true → who = c.cfg.executor ∧ pos.key = c.cfg.initial ∧ 0 < x ∧ 0 < y ∧ minimum = 0) ∧
    posted = legs s.market who s.market.vault x y ∧
    0 < result ∧ minimum ≤ result ∧
    (after.now.inventory bin true).total = (s.now.inventory bin true).total + result ∧
    ∃ price terms row, after.now.cache.cache bin = some price ∧
      Liquidity.Admitted (LiquidityPosted.request c pos.state bin x y minimum price)
        pos.base.reserve pos.quote.reserve pos.base.total terms ∧ result = terms.minted ∧
      LiquidityHistory.lookup after.now bin true pos.slot = some row ∧
      row.shares = pos.base.current.shares + result
  | .remove q, pos, after, posted, result =>
    ∃ x y, withdraw pos.base pos.quote q c.cfg.baseTick c.cfg.quoteTick = some (x,y) ∧
      posted = legs s.market s.market.vault who x.2 y.2 ∧ Released pos x y after ∧
      result = x.2 + y.2 ∧ 0 < result ∧ c.cfg.baseTick ∣ x.2 ∧ c.cfg.quoteTick ∣ y.2 ∧
      x.1.total + q = pos.base.total ∧ x.1.current.shares + q = pos.base.current.shares ∧
      (q = pos.base.total → after.now.cache.cache pos.key = none ∧
        x.1.reserve = 0 ∧ y.1.reserve = 0)
  | .collect, pos, after, posted, result =>
    ∃ x y, collectPair pos.base pos.quote c.cfg.baseTick c.cfg.quoteTick = (x,y) ∧
      posted = legs s.market s.market.vault who x.2 y.2 ∧ Released pos x y after ∧
      result = x.2 + y.2 ∧ c.cfg.baseTick ∣ x.2 ∧ c.cfg.quoteTick ∣ y.2 ∧
      collectPair x.1 y.1 c.cfg.baseTick c.cfg.quoteTick = ((x.1,0),(y.1,0)) ∧
      ∀ {w : Fin n} {v : State n} {again : Pick c after w raw .collect} {ys},
        Effect again ys v → ys = []

theorem computed {r : LiquidityPosted.Route}
    (ready : Ready c s) (name : t.signature.root = r.name)
    (parsed : LiquidityPosted.read c t r = some (raw,kind)) (paid : Effect p ops z) :
    ∃ result, amount c s z t who (edit kind) = some result ∧ Receipt p z ops result := by
  cases kind with
  | add bin x y minimum launch =>
    obtain ⟨key,reserved,executor,order,_,_,price,terms,cached,valid,pos,bound,issued,
      row,atSlot,shares⟩ := paid.deposit ready
    simp only [Receipt,key]
    have increased := (total p).symm
    rw [increased] at issued
    refine ⟨terms.minted,?_,trivial,reserved,executor,order,pos,bound,issued,price,terms,row,
      cached,valid,rfl,atSlot,shares⟩
    simp only [edit,amount,name,LiquidityPosted.named,Option.bind_eq_bind,Option.bind_some,
      parsed,pure,rise,key,issued,Nat.add_sub_cancel_left]
  | remove q =>
    obtain ⟨x,y,outputs,order,paidOut,pos,b,q',total',shares,last⟩ := paid.removal ready
    obtain ⟨left,right⟩ := gains paidOut
    exact ⟨_,by simp only [edit,amount,left,right],x,y,outputs,order,paidOut,rfl,pos,b,q',
      total',shares,fun eq => ⟨(last eq).1,(last eq).2.1,(last eq).2.2.1⟩⟩
  | collect =>
    obtain ⟨x,y,outputs,order,paidOut,b,q,idle,_⟩ := paid.fees ready
    obtain ⟨left,right⟩ := gains paidOut
    exact ⟨_,by simp only [edit,amount,left,right],x,y,outputs,order,paidOut,rfl,b,q,idle,
      fun next => paid.no_repeat ready next⟩

end SoraSwap.DlmmReturn
