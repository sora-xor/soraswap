/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xFailure

/-!
Feed the decoded caller slots into the actual plan consumer. The returned
table, rejection and authorized ledger transition agree with the N3x
specification. Only the decoded quote is observed by the two-run theorem.
-/
namespace SoraSwap.CodeC10N3xSettlement
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodeC10Memory (Word Image lift)
open CodeC10N3xChecks (Certified)
open CodeC10N3xRuntime (Host)
open CodeC10N3xReplay (quote Setup)
open CodeC10N3xFailure (Propagates)
open CodeC10N3xAmounts (response target)
open CodeC10N3xTable (copied)
open CodeC10N3xCompute (calculate agreement)
open CodeC10N3xPlan (Attempt applyPlan)
open CodeQuoteEval (Scales)
open CodeQuoteCalls (Order)
open CodeQuotePlan (Request consume)
open N3xExecution.Projection

def readback (o : Order) (decode : Word → Option Nat) (v : Image) :=
  (List.range' 0 o.size).mapM fun i => decode (copied o (lift v) i)

def observe (h : Host) (f : File) (o : Order) (origin : Word)
    (decode : Word → Option Nat) (first : Image) : Option (List Nat) := do
  let (_,v) ← quote h f o origin first
  readback o decode v

def settle {n : Nat} (h : Host) (f : File) (c : Config n) (book : Book) (l : Ledger.State n)
    (a : Attempt n) (origin : Word) (decode : Word → Option Nat) (first : Image) := do
  guard (a.ctx.assetOps ∧ a.ctx.actor ≠ c.hub.vault)
  let xs ← observe h f a.request.order origin decode first
  let p ← consume c book a.ctx.actor a.request xs
  let m ← Ledger.run a.ctx.auth l p.ops
  return (p,m)

variable {n : Nat} {x : Loaded} {c : Config n} {book : Book} {sc : Nat → Option Nat}
  {a : Attempt n} {h : Host} {b origin : Word} {decode : Word → Option Nat} {first : Image}
  {r : Request} {ctx : Context n} {xs : List Nat} {o : Order} {v : Image}

theorem width (ok : response c ctx book (target r.order) r.args = some xs) :
    xs.length = r.order.size := by
  cases r <;> simp only [Request.order,Request.args,target,response] at ok
  all_goals
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
    rfl

theorem collect {get : Nat → Option Nat} {j : Nat}
    (exactValues : ∀ i < xs.length, get (j+i) = xs[i]?) :
    (List.range' j xs.length).mapM get = some xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih =>
    have hd : get j = some x := exactValues 0 (by simp)
    have tl : (List.range' (j+1) xs.length).mapM get = some xs := by
      apply ih
      intro i hi
      rw [Nat.add_assoc,Nat.add_comm 1 i]
      exact exactValues (i+1) (by simpa using hi)
    simp [List.range',List.mapM_cons,hd,tl]

theorem decoded (length : xs.length = o.size)
    (values : ∀ i < o.size, decode (copied o (lift v) i) = xs[i]?) :
    readback o decode v = some xs := by
  unfold readback
  rw [← length]
  exact collect (by simpa [length] using values)

structure Runtime (h : Host) (f : File) (c : Config n) (book : Book) (sc : Nat → Option Nat)
    (a : Attempt n) (b origin : Word) (decode : Word → Option Nat) (first : Image) : Prop where
  ready : Setup h f c book sc a b origin decode first
  nested : Propagates h f c book sc a origin first

theorem observed (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first) :
    observe h x.file a.request.order origin decode first =
      response c a.ctx book (target a.request.order) a.request.args ∧
    (quote h x.file a.request.order origin first = none ↔
      response c a.ctx book (target a.request.order) a.request.args = none) := by
  have eq := agreement ok.ready.prices.bodies precision a.ctx book a.scratch a.depth a.request
  cases result : response c a.ctx book (target a.request.order) a.request.args with
  | none =>
    have reject := CodeC10N3xFailure.abort ok env.ready env.nested (eq.trans result)
    simp [observe,reject]
  | some xs =>
    obtain ⟨_,u,v,actual,_,values⟩ := CodeC10N3xReplay.executes ok env.ready (eq.trans result)
    simp [observe,actual,decoded (width result) values]

variable {l m : Ledger.State n} {p : Plan n}

theorem execution (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first) :
    settle h x.file c book l a origin decode first = execute c a.ctx book l a.request.input := by
  rw [← CodeC10N3xPlan.execution (a := a) ok.ready.prices.bodies precision]
  unfold settle
  rw [(observed ok precision env).1]
  simp only [applyPlan,CodeC10N3xPlan.plan,agreement ok.ready.prices.bodies precision,guard]
  split <;> simp [Option.bind_assoc]

theorem accounting (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first)
    (ran : settle h x.file c book l a origin decode first = some (p,m)) :
    a.ctx.assetOps ∧ a.ctx.initialized ∧ Ledger.run a.ctx.auth l p.ops = some m ∧
    ∀ asset account, m.balance asset account +
      N3xExecution.charge c a.ctx book asset account a.request.input =
      l.balance asset account + N3xExecution.receipt c a.ctx book asset account a.request.input := by
  rw [execution ok precision env,
    ← CodeC10N3xPlan.execution (a := a) ok.ready.prices.bodies precision] at ran
  exact CodeC10N3xPlan.accounting ok.ready.prices.bodies precision ran

theorem rollback (ok : Certified x) (precision : Scales c sc)
    (env : Runtime h x.file c book sc a b origin decode first)
    {left right : List (Ledger.Op n)} {op : Ledger.Op n}
    (ready : prepare c a.ctx book a.request.input = some p) (split : p.ops = left ++ op :: right)
    (pre : Ledger.run a.ctx.auth l left = some m) (fail : Ledger.step a.ctx.auth m op = none) :
    settle h x.file c book l a origin decode first = none ∧
    (settle h x.file c book l a origin decode first).getD (⟨book,[],none⟩,l) =
      (⟨book,[],none⟩,l) := by
  rw [execution ok precision env,(N3xExecution.rollback ready split pre fail).1]
  exact ⟨rfl,rfl⟩

/-- Neither success nor failure of the quote depends on other private
state when the request, book, configuration and both gates agree.
Settlement itself can depend on actor authorization and balances. -/
theorem independent {a' : Attempt n} {h' : Host} {decode' : Word → Option Nat}
    {b' origin' : Word} {first' : Image} {sc' : Nat → Option Nat}
    (ok : Certified x) (prec : Scales c sc) (prec' : Scales c sc')
    (left : Runtime h x.file c book sc a b origin decode first)
    (right : Runtime h' x.file c book sc' a' b' origin' decode' first')
    (request : a.request = a'.request) (init : a.ctx.initialized = a'.ctx.initialized)
    (scale : scales c.hub a.ctx = scales c.hub a'.ctx) :
    observe h x.file a.request.order origin decode first =
      observe h' x.file a'.request.order origin' decode' first' ∧
    (quote h x.file a.request.order origin first = none ↔
      quote h' x.file a'.request.order origin' first' = none) := by
  obtain ⟨one,reject⟩ := observed ok prec left
  obtain ⟨two,reject'⟩ := observed ok prec' right
  rw [one,two,reject,reject',request]
  cases a'.request <;> simp +instances only [Request.order,Request.args,target,response,
    quoteMint,quoteAssets,init,scale,and_self]

end SoraSwap.CodeC10N3xSettlement
