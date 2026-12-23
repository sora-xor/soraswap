/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xCompute

/-!
The C10 evaluator supplies every quote value to the source caller model.
This model checks authorization, consumes the table and runs the complete
batch atomically. Physical storage and publication are separate obligations.
-/
namespace SoraSwap.CodeC10N3xPlan
open CodeC10Image (File)
open CodeC10N3xCompute (Verified calculate agreement)
open CodeQuoteEval (Table Scales)
open CodeQuotePlan (Request consume payout)
open N3xExecution.Projection

variable {n : Nat} {file : File} {c : Config n} {sc : Nat → Option Nat}

structure Attempt (n : Nat) where
  ctx : Context n
  request : Request
  scratch : Table
  depth : Nat

def plan (file : File) (c : Config n) (sc : Nat → Option Nat) (s : Book) (a : Attempt n) :=
  if a.ctx.assetOps ∧ a.ctx.actor ≠ c.hub.vault then
    (calculate file c a.ctx s sc a.scratch a.depth a.request).bind
      (consume c s a.ctx.actor a.request)
  else none

def applyPlan (file : File) (c : Config n) (sc : Nat → Option Nat)
    (s : Book) (l : Ledger.State n) (a : Attempt n) : Option (Plan n × Ledger.State n) := do
  let p ← plan file c sc s a
  let m ← Ledger.run a.ctx.auth l p.ops
  return (p,m)

def post (file : File) (c : Config n) (sc : Nat → Option Nat)
    (s : Book) (l : Ledger.State n) (a : Attempt n) :=
  (applyPlan file c sc s l a).getD (⟨s,[],none⟩,l)

variable {s : Book} {a : Attempt n} {p : Plan n} {l m : Ledger.State n}
  {paid : Nat} {coin : Ledger.Asset} {who : Fin n}

theorem exactPlan (ok : Verified file) (precision : Scales c sc) (s : Book) (a : Attempt n) :
    plan file c sc s a = prepare c a.ctx s a.request.input := by
  obtain ⟨ctx,r,t,d⟩ := a
  simp only [plan,agreement ok precision]
  cases r with
  | deposit x y z =>
    simp only [Request.input,Request.args,Request.order,CodeC10N3xAmounts.target,
      CodeC10N3xAmounts.response,prepare]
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
    simp only [Request.input,Request.args,Request.order,CodeC10N3xAmounts.target,
      CodeC10N3xAmounts.response,
      prepare,quoteRedeem]
    unfold quoteAssets
    simp only [← and_assoc]
    split
    · rename_i h
      split <;> simp [h.1,h.2,payout]
    · rename_i h
      exact (ite_eq_right (fun p => h p.1.1)).symm

theorem execution (ok : Verified file) (precision : Scales c sc) :
    applyPlan file c sc s l a = execute c a.ctx s l a.request.input := by
  rw [applyPlan,exactPlan ok precision]
  rfl

theorem posts (ok : Verified file) (precision : Scales c sc) :
    post file c sc s l a = commit c a.ctx s l a.request.input := by
  rw [post,execution ok precision]
  rfl

theorem rollback (ok : Verified file) (precision : Scales c sc)
    {left right : List (Ledger.Op n)} {op : Ledger.Op n}
    (ready : plan file c sc s a = some p) (split : p.ops = left ++ op :: right)
    (pre : Ledger.run a.ctx.auth l left = some m) (fail : Ledger.step a.ctx.auth m op = none) :
    applyPlan file c sc s l a = none ∧ post file c sc s l a = (⟨s,[],none⟩,l) := by
  rw [exactPlan ok precision] at ready
  rw [execution ok precision,posts ok precision]
  exact N3xExecution.rollback ready split pre fail

theorem accounting (ok : Verified file) (precision : Scales c sc)
    (ran : applyPlan file c sc s l a = some (p,m)) :
    a.ctx.assetOps ∧ a.ctx.initialized ∧ Ledger.run a.ctx.auth l p.ops = some m ∧
    ∀ asset account, m.balance asset account +
      N3xExecution.charge c a.ctx s asset account a.request.input =
      l.balance asset account + N3xExecution.receipt c a.ctx s asset account a.request.input := by
  rw [execution ok precision] at ran
  obtain ⟨auth,init⟩ := N3xExecution.authorized ran
  exact ⟨auth,init,(N3xExecution.executed.mp ran).2,N3xExecution.balances ran⟩

theorem custody (ok : Verified file) (precision : Scales c sc)
    (prior : N3xExecution.Invariant c s l paid) (a : Attempt n) :
    N3xExecution.Invariant c (post file c sc s l a).1.book (post file c sc s l a).2 paid := by
  rw [posts ok precision]
  have preserved := N3xExecution.preserved prior a.ctx (a.request.input (n := n))
  cases a with | mk ctx r t d => cases r <;> exact preserved

/-- An upper bound computed from the authorized principals alone, even
if two or three basket legs use exactly the same asset. -/
def requested (c : Config n) (coin : Ledger.Asset) (who : Fin n) (a : Attempt n) :=
  if a.ctx.initialized ∧ a.ctx.assetOps ∧ who = a.ctx.actor then
    match a.request with
    | .deposit x y z => N3xLedger.totalAt c.hub coin x y z
    | .burn q => if c.hub.token = coin then q else 0
  else 0

theorem bounded (ok : Verified file) (precision : Scales c sc) (outside : who ≠ c.hub.vault) :
    l.balance coin who ≤ (post file c sc s l a).2.balance coin who + requested c coin who a := by
  unfold post
  cases ran : applyPlan file c sc s l a with
  | none => simp
  | some result =>
    obtain ⟨p',m'⟩ := result
    obtain ⟨auth,init,_,eq⟩ := accounting ok precision ran
    have charge : N3xExecution.charge c a.ctx s coin who a.request.input =
        requested c coin who a := by
      unfold requested
      cases a.request <;> simp only [N3xExecution.charge,Request.input,ite_eq_right outside,Nat.add_zero]
      all_goals by_cases same : who = a.ctx.actor <;> simp [auth,init,same]
    rw [Option.getD_some,← charge,eq]
    exact Nat.le_add_right _ _

theorem untouched (ok : Verified file) (precision : Scales c sc)
    (outside : who ≠ c.hub.vault) (other : who ≠ a.ctx.actor) :
    (post file c sc s l a).2.balance coin who = l.balance coin who := by
  unfold post
  cases ran : applyPlan file c sc s l a with
  | none => rfl
  | some result =>
    obtain ⟨p',m'⟩ := result
    have eq := (accounting ok precision ran).2.2.2 coin who
    cases h : a.request <;>
      simpa [h,Request.input,N3xExecution.charge,N3xExecution.receipt,outside,other] using eq

def run (file : File) (c : Config n) (sc : Nat → Option Nat) :
    Book → Ledger.State n → List (Attempt n) → Book × Ledger.State n
  | b,l,[] => (b,l)
  | b,l,a :: rest =>
    let result := post file c sc b l a
    run file c sc result.1.book result.2 rest

variable {xs : List (Attempt n)}

theorem history (ok : Verified file) (precision : Scales c sc)
    (prior : N3xExecution.Invariant c s l paid) :
    let out := run file c sc s l xs
    N3xExecution.Invariant c out.1 out.2 paid ∧
    ∀ user, user ≠ c.hub.vault → ∀ asset,
      l.balance asset user ≤ out.2.balance asset user +
        (xs.map (requested c asset user)).sum ∧
      ((∀ action ∈ xs, user ≠ action.ctx.actor) →
        out.2.balance asset user = l.balance asset user) := by
  induction xs generalizing s l with
  | nil => exact ⟨prior,fun _ _ _ => ⟨Nat.le_refl _, fun _ => rfl⟩⟩
  | cons head tail ih =>
    obtain ⟨inv,accounts⟩ := ih (custody ok precision prior head)
    rw [run]
    refine ⟨inv,fun user outside asset => ?_⟩
    obtain ⟨limit,frozen⟩ := accounts user outside asset
    constructor
    · have first := bounded (s := s) (l := l) (coin := asset) (a := head) ok precision outside
      simp only [List.map_cons,List.sum_cons]
      omega
    · intro no
      exact (frozen (fun a ha => no a (List.mem_cons_of_mem _ ha))).trans
        (untouched ok precision outside (no head (by simp)))

open CodeC10Policy (Loaded)
open CodeC10N3xAmounts (Enter Exit Selection Handoff method card Reads)
open CodeQuoteCalls (Slot Log)
open CodeQuoteBinding (ticket)
open CodeQuoteDelivery (amount operation extra)
open CodeC10Origin (start)
open CodePublicFrame (Names render)

structure Ready (x : Loaded) : Prop where
  bodies : Verified x.file
  amounts : ∀ slot, CodeC10N3xAmounts.Verified x slot

def Covered (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ Ready x

theorem covered {files : List Loaded} (math : CodeC10N3xCompute.All files)
    (sites : ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧
      ∀ slot, CodeC10N3xAmounts.Verified x slot) : Covered files := by
  obtain ⟨x,mem,hub,slots⟩ := sites
  exact ⟨x,mem,hub,math x mem hub,slots⟩

variable {x : Loaded} {slot : Slot} {child ret u : CodeFacts.Bank} {log : Log}
  {outer : CodeFacts.Word → Option Nat} {α : Type} {alg : CodeSelection.Algebra α}
  {view : α → String} {pub : CodePublish.Primitives α} {names : Names n} {scope : String} {tmp : α}

/-- The extracted evaluator discharges the arithmetic premise. Physical
storage must pass its results to the caller in the specified order. -/
theorem delivered (ok : Ready x) (precision : Scales c sc)
    (ran : applyPlan x.file c sc s l a = some (p,m))
    (path : Selection x slot u log)
    (input : Enter x.file slot.order child) (exit : Exit x.file slot.order ret)
    (order : a.request.order = slot.order)
    (link : Handoff slot.order a.request log child ret outer
      (CodeC10N3xCompute.meaning (calculate x.file c a.ctx s sc a.scratch a.depth a.request)))
    (user : CodeC10Authority.Run (CodeC10Image.text x.file) (method slot.order) alg.authority
      (start (card slot)) (alg.reg (method slot.order).reg) tmp)
    (reads : Reads x u outer alg view names c a.ctx.actor scope)
    (keep : CodeDelivery.Preserves (card slot) alg pub view)
    (live : 0 < amount slot (ticket c s a.request)) :
    Ledger.run a.ctx.auth l p.ops = some m ∧
    (ticket c s a.request)[slot.index]? = some (amount slot (ticket c s a.request)) ∧
    operation c a.ctx.actor slot (ticket c s a.request) ∈ p.ops ∧
    ∃ packet, CodeC10Visible.observe x.file (card slot) alg pub view = some (packet,packet) ∧
      ((card slot).op,some packet) =
        render names (operation c a.ctx.actor slot (ticket c s a.request)) (extra scope slot) := by
  rw [execution ok.bodies precision] at ran
  obtain ⟨prepareOK,posted⟩ := N3xExecution.executed.mp ran
  have body := CodeC10N3xCompute.computes ok.bodies precision a.ctx s a.scratch a.depth
    (ok.amounts slot).child input order
  exact ⟨posted,CodeC10N3xAmounts.delivered (ok.amounts slot) path input exit order prepareOK
    body link user reads keep live⟩

end SoraSwap.CodeC10N3xPlan
