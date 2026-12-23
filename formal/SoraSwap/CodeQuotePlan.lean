/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteViews
import SoraSwap.CodeQuoteCalls

/-!
Consume the private return tables in Kotodama order. The caller here is
a source-level model. It checks authorization and rejects self transfers,
empty payouts and malformed tables. The numbers come from the extracted
quote program. Its result determines the book, ledger batch and response.
-/
namespace SoraSwap.CodeQuotePlan
open CodeQuoteCalls (Order)
open CodeQuoteEval (context Scales Table)
open CodeQuoteTable (Verified)
open CodeQuoteViews (mintTerms burnTerms)
open CodeImage (File)
open N3xExecution.Projection

inductive Request where
  | deposit (x y z : Nat)
  | burn (q : Nat)

def Request.order : Request → Order
  | .deposit .. => .mint
  | .burn .. => .burn

def Request.args : Request → List Nat
  | .deposit x y z => [x,y,z]
  | .burn q => [q]

variable {n : Nat}

def Request.input : Request → Input n
  | .deposit x y z => .deposit x y z
  | .burn q => .burn q

def credit (l : N3x.Leg) (amount fee : Nat) : N3x.Leg :=
  ⟨l.basket + (amount-fee),l.fees+fee,l.custody+amount⟩

def debit (l : N3x.Leg) (amount fee : Nat) : N3x.Leg :=
  ⟨l.basket - (amount+fee),l.fees+fee,l.custody-amount⟩

def consume (c : Config n) (s : Book) (who : Fin n) : Request → List Nat → Option (Plan n)
  | .deposit x y z,[m,a,b,d] =>
    let h := c.hub
    let basket := s.basket
    let next := { s with
      basket := ⟨credit basket.a x a,credit basket.b y b,credit basket.c z d,basket.total+m⟩
      mintFees := s.mintFees+(a+b+d) }
    if 0 < m then
      some ⟨next,N3xLedger.send h who h.vault x y z ++ [⟨h.token,.mint who m⟩],some m⟩
    else none
  | .burn q,[x,y,z,a,b,d] =>
    let h := c.hub
    let basket := s.basket
    let next := { s with
      basket := ⟨debit basket.a x a,debit basket.b y b,debit basket.c z d,basket.total-q⟩
      redeemFees := s.redeemFees+a+b+d }
    if 0 < x+y+z then
      some ⟨next,⟨h.token,.burn who q⟩ :: N3xLedger.send h h.vault who x y z,some (x+y+z)⟩
    else none
  | _,_ => none

def results (file : File) (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat)
    (t : Table) (d : Nat) (r : Request) :=
  CodeQuoteEval.run file (context c ctx s sc t) (d+3) r.order.target r.args

def plan (file : File) (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat)
    (t : Table) (d : Nat) (r : Request) :=
  if ctx.assetOps ∧ ctx.actor ≠ c.hub.vault then
    (results file c ctx s sc t d r).bind (consume c s ctx.actor r)
  else none

def executePlan (file : File) (c : Config n) (ctx : Context n) (s : Book) (l : Ledger.State n)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (r : Request) := do
  let p ← plan file c ctx s sc t d r
  let m ← Ledger.run ctx.auth l p.ops
  return (p,m)

variable {file : File} {c : Config n} {sc : Nat → Option Nat}

theorem released (leg : N3x.Leg) (q total bps tick : Nat)
    (low : bps < 10000) (pos : 0 < tick) :
    debit leg (N3xLedger.payout leg q total bps tick) (N3x.fee (N3x.gross leg q total tick) bps tick)
      = N3x.release leg q total bps tick := by
  have h : N3x.fee (N3x.gross leg q total tick) bps tick ≤ N3x.gross leg q total tick :=
    Pricing.proportional_bound _ (Nat.le_of_lt low) (by decide) pos
  simp only [debit,N3xLedger.payout,N3x.contribution,N3x.release,Nat.sub_add_cancel h]

theorem payout (c : Config n) (s : Book) (a : Fin n) (q : Nat) :
    consume c s a (.burn q) (CodeQuoteViews.burn c s q (amounts c s q)) =
      if 0 < sum (amounts c s q) then some (burnPlan c s a q) else none := by
  obtain ⟨u,v,w,_⟩ := c.hub.ticks.positive
  simp only [CodeQuoteViews.burn,CodeQuoteViews.charges,amounts,consume,sum,burnPlan,
    released _ _ _ _ _ c.redeemBound u,released _ _ _ _ _ c.redeemBound v,
    released _ _ _ _ _ c.redeemBound w,Nat.add_assoc]
  rfl

theorem matchesPlan (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d : Nat) (r : Request) :
    plan file c ctx s sc t d r = prepare c ctx s r.input := by
  unfold plan results
  cases r with
  | deposit x y z =>
    simp only [Request.input,Request.args,Request.order,Order.target,mintTerms ok precision,prepare]
    have out : consume c s ctx.actor (.deposit x y z)
        (CodeQuoteViews.deposit c x y z (minted c x y z)) =
        if 0 < minted c x y z then some (depositPlan c s ctx.actor x y z) else none := rfl
    unfold quoteMint
    simp only [← and_assoc]
    split
    · rename_i h
      split <;> simp [h.1,h.2,out]
    · rename_i h
      exact (ite_eq_right (fun p => h p.1.1)).symm
  | burn q =>
    simp only [Request.input,Request.args,Request.order,Order.target,burnTerms ok precision,
      prepare,quoteRedeem]
    unfold quoteAssets
    simp only [← and_assoc]
    split
    · rename_i h
      split <;> simp [h.1,h.2,payout]
    · rename_i h
      exact (ite_eq_right (fun p => h p.1.1)).symm

theorem execution (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (l : Ledger.State n) (t : Table) (d : Nat) (r : Request) :
    executePlan file c ctx s l sc t d r = execute c ctx s l r.input := by
  rw [executePlan,matchesPlan ok precision]
  rfl

variable {ctx : Context n} {s : Book} {l m : Ledger.State n} {t : Table} {d paid : Nat}
  {r : Request} {p : Plan n}

theorem accounting (ok : Verified file) (precision : Scales c sc)
    (successful : executePlan file c ctx s l sc t d r = some (p,m)) :
    ctx.assetOps ∧ ctx.initialized ∧ Ledger.run ctx.auth l p.ops = some m ∧
    ∀ coin who, m.balance coin who + N3xExecution.charge c ctx s coin who r.input =
      l.balance coin who + N3xExecution.receipt c ctx s coin who r.input := by
  rw [execution ok precision] at successful
  obtain ⟨auth,init⟩ := N3xExecution.authorized successful
  exact ⟨auth,init,(N3xExecution.executed.mp successful).2,N3xExecution.balances successful⟩

theorem custody (ok : Verified file) (precision : Scales c sc)
    (prior : N3xExecution.Invariant c s l paid) :
    let (p,m) := (executePlan file c ctx s l sc t d r).getD (⟨s,[],none⟩,l)
    N3xExecution.Invariant c p.book m paid := by
  rw [execution ok precision]
  have preserved := N3xExecution.preserved prior ctx (r.input (n := n))
  cases r <;> exact preserved

end SoraSwap.CodeQuotePlan
