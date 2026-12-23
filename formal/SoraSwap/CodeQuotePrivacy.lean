/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteViews

/-!
The observations are the complete optional return tables of the two
private calculations and three views. They include every fee and the
distinction between rejection and a successful zero. The model exposes
neither timing nor the host's internal reads or errors.
-/
namespace SoraSwap.CodeQuotePrivacy
open CodeQuoteEval
open CodeQuoteTable (Verified program)
open CodeQuoteTerms (issuance redemption)
open CodeImage (File)
open N3xExecution.Projection (Config Context Book)

/-- Any missing metadata read or uninitialized hub blocks all five returns. -/
def ready (e : Inputs) :=
  e.field 4 = 1 ∧ e.readable (e.field 22) ∧ e.readable (e.field 24) ∧
    e.readable (e.field 25) ∧ e.readable (e.field 26)

instance (e : Inputs) : Decidable (ready e) := by unfold ready; infer_instance

/-- Only the effective ticks are needed. Distinct asset identifiers or
    a missing scale and an explicit 28 can give the same observation. -/
def basket (e : Inputs) :=
  (unitOf e (e.field 22),unitOf e (e.field 24),unitOf e (e.field 25),unitOf e (e.field 26),
    e.field 27,e.field 28,e.field 29)

def mintInputs (e : Inputs) :=
  if ready e then some (basket e,e.field 50,e.field 63,e.field 64,e.field 65,e.field 66) else none

def burnInputs (e : Inputs) :=
  if ready e then some (basket e,e.field 2,e.field 62) else none

variable {f g : File} {a b : Inputs}

theorem unavailable (ok : Verified f) (h : ¬ready a) (d x y z q : Nat) :
    run f a (d+3) 2038 [x,y,z] = none ∧ run f a (d+3) 2821 [q] = none := by
  rw [issuance ok,redemption ok]
  constructor
  · apply ite_eq_right
    exact fun ⟨init,ra,rb,rc,_,_,_,_,_,hub⟩ => h ⟨init,hub,ra.1,rb.1,rc.1⟩
  · apply ite_eq_right
    exact fun ⟨init,_,_,_,hub,_,ra,rb,rc⟩ => h ⟨init,hub,ra,rb,rc⟩

theorem mintTerms (left : Verified f) (right : Verified g) (same : mintInputs a = mintInputs b)
    (d k x y z : Nat) :
    run f a (d+3) 2038 [x,y,z] = run g b (k+3) 2038 [x,y,z] := by
  by_cases ha : ready a <;> by_cases hb : ready b <;>
    simp only [mintInputs,ha,hb,↓reduceIte,Option.some.injEq,basket,Prod.mk.injEq] at same
  · obtain ⟨⟨u,v,w,t,r,s,p⟩,fee,ta,tb,tc,tol⟩ := same
    obtain ⟨ia,ma,ra,sa,pa⟩ := ha
    obtain ⟨ib,mb,rb,sb,pb⟩ := hb
    rw [issuance left,issuance right]
    simp +instances only [CodeQuoteTerms.minted,CodeQuoteTerms.proceeds,CodeQuoteTerms.inside,
      CodeQuoteTerms.net,CodeQuoteTerms.tax,CodeQuoteHelpers.largestGap,u,v,w,t,r,s,p,
      fee,ta,tb,tc,tol,ia,ma,ra,sa,pa,ib,mb,rb,sb,pb]
    rfl
  · contradiction
  · contradiction
  · exact (unavailable left ha d x y z 0).1.trans (unavailable right hb k x y z 0).1.symm

theorem burnTerms (left : Verified f) (right : Verified g) (same : burnInputs a = burnInputs b)
    (d k q : Nat) :
    run f a (d+3) 2821 [q] = run g b (k+3) 2821 [q] := by
  by_cases ha : ready a <;> by_cases hb : ready b <;>
    simp only [burnInputs,ha,hb,↓reduceIte,Option.some.injEq,basket,Prod.mk.injEq] at same
  · obtain ⟨⟨u,v,w,t,r,s,p⟩,total,fee⟩ := same
    obtain ⟨ia,ma,ra,sa,pa⟩ := ha
    obtain ⟨ib,mb,rb,sb,pb⟩ := hb
    rw [redemption left,redemption right]
    simp +instances only [CodeQuoteTerms.outputs,CodeQuoteTerms.payout,CodeQuoteTerms.chargeOut,
      CodeQuoteTerms.gross,u,v,w,t,r,s,p,total,fee,ia,ma,ra,sa,pa,ib,mb,rb,sb,pb]
  · contradiction
  · contradiction
  · exact (unavailable left ha d 0 0 0 q).2.trans (unavailable right hb k 0 0 0 q).2.symm

theorem mintView (left : Verified f) (right : Verified g) (same : mintInputs a = mintInputs b)
    (d k x y z : Nat) :
    run f a (d+4) 2664 [x,y,z] = run g b (k+4) 2664 [x,y,z] := by
  rw [unfoldRun (count := 3) left (d+3) (by decide) rfl,
    unfoldRun (count := 3) right (k+3) (by decide) rfl]
  simp [program,CodeQuoteTable.quoteMint,execute,eval,mintTerms left right same d k,issuance right,
    apply_if,apply_some,put,CodeQuoteTerms.minted,CodeQuoteTerms.proceeds]

theorem redeemView (left : Verified f) (right : Verified g) (same : burnInputs a = burnInputs b)
    (d k q : Nat) :
    run f a (d+4) 2690 [q] = run g b (k+4) 2690 [q] := by
  rw [unfoldRun (count := 1) left (d+3) (by decide) rfl,
    unfoldRun (count := 1) right (k+3) (by decide) rfl]
  simp [program,CodeQuoteTable.quoteRedeem,CodeQuoteTable.sum,execute,eval,
    burnTerms left right same d k,redemption right,apply_if,apply_some,put,CodeQuoteTerms.outputs]

theorem assetsView (left : Verified f) (right : Verified g) (same : burnInputs a = burnInputs b)
    (d k q : Nat) :
    run f a (d+4) 2724 [q] = run g b (k+4) 2724 [q] := by
  rw [unfoldRun (count := 1) left (d+3) (by decide) rfl,
    unfoldRun (count := 1) right (k+3) (by decide) rfl]
  simp [program,CodeQuoteTable.quoteAssets,execute,eval,burnTerms left right same d k,
    redemption right,apply_if,apply_some,put,CodeQuoteTerms.outputs]

structure Same (f g : File) (a b : Inputs) : Prop where
  deposit : ∀ d k x y z, run f a (d+3) 2038 [x,y,z] = run g b (k+3) 2038 [x,y,z]
  burn : ∀ d k q, run f a (d+3) 2821 [q] = run g b (k+3) 2821 [q]
  mint : ∀ d k x y z, run f a (d+4) 2664 [x,y,z] = run g b (k+4) 2664 [x,y,z]
  redeem : ∀ d k q, run f a (d+4) 2690 [q] = run g b (k+4) 2690 [q]
  assets : ∀ d k q, run f a (d+4) 2724 [q] = run g b (k+4) 2724 [q]

def projection (e : Inputs) := (mintInputs e,burnInputs e)

theorem noninterference (left : Verified f) (right : Verified g)
    (same : projection a = projection b) : Same f g a b := by
  obtain ⟨m,r⟩ := Prod.mk.inj same
  exact ⟨mintTerms left right m,burnTerms left right r,mintView left right m,
    redeemView left right r,assetsView left right r⟩

variable {n : Nat}

def available (c : Config n) (ctx : Context n) :=
  ctx.initialized && N3xExecution.Projection.scales c.hub ctx

/-- This projection ignores account identities, permissions, custody and
    fee reserves. A blocked quote reveals only that it is blocked. -/
def parameters (c : Config n) (ctx : Context n) (s : Book) :=
  let u := c.hub.ticks
  let b := s.basket
  let legs := (u.hub,u.a,u.b,u.c,b.a.basket,b.b.basket,b.c.basket)
  (if available c ctx then some (legs,c.mintBps,c.target.a,c.target.b,c.target.c,s.tolerance)
    else none,
   if available c ctx then some (legs,b.total,c.redeemBps) else none)

theorem projected (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat)
    (t : Table) (precision : available c ctx → Scales c sc) :
    projection (context c ctx s sc t) = parameters c ctx s := by
  have reads : ready (context c ctx s sc t) ↔ available c ctx := by
    simp [ready,context,available,N3xExecution.Projection.scales,CodeQuoteViews.flag_one,
      and_assoc,and_comm]
  unfold projection mintInputs burnInputs parameters
  by_cases h : available c ctx
  · have ticks := precision h
    simp only [reads,h,↓reduceIte]
    simp [basket,unitOf,scaleOf,context,ticks.a,ticks.b,ticks.third,ticks.token]
  · simp [reads,h]

/-- A secret may influence the entire modeled environment, including
    authority, ledger admission policy and scratch memory. Only the
    quote parameters must coincide between runs. -/
theorem independent (ok : Verified f) (c : Privacy.Secrets → Config n)
    (ctx : Privacy.Secrets → Context n) (s : Privacy.Secrets → Book)
    (sc : Privacy.Secrets → Nat → Option Nat) (t : Privacy.Secrets → Table)
    (precision : ∀ i, available (c i) (ctx i) → Scales (c i) (sc i))
    (same : ∀ i j, parameters (c i) (ctx i) (s i) = parameters (c j) (ctx j) (s j)) :
    ∀ i j, Same f f (context (c i) (ctx i) (s i) (sc i) (t i))
      (context (c j) (ctx j) (s j) (sc j) (t j)) := by
  intro i j
  apply noninterference ok ok
  rw [projected _ _ _ _ _ (precision i),projected _ _ _ _ _ (precision j),same i j]

end SoraSwap.CodeQuotePrivacy
