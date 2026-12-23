/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketPrograms

/-!
Successful calls update exactly the projected storage and ledger.
Clearing reserves in the staged writes commits only with all transfers.
Key zero models the fixed authority. The frame rule extends to arbitrary
unrelated storage through the default field function.
-/
namespace SoraSwap.CodeBasketSafety
open CodeBasketEval (stage run Receipt expected fields)
open CodeBasketTable (Checked)
open CodeQuoteEval (Table Scales)
open CodePolicy (Loaded)
open N3xExecution.Projection

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}
  {ctx : Context n} {s : Book} {l m : Ledger.State n} {p : Plan n} {k : Input n}
  {t : Table} {d paid : Nat} {out : Receipt n}

def memory (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat) (t : Table) :=
  (CodeBasketSteps.frame c ctx s sc t).field

def applyWrites (before : Nat → Nat) (out : Receipt n) (key : Nat) :=
  (out.writes.lookup key).getD (before key)

def commit (x : Loaded) (c : Config n) (ctx : Context n) (s : Book) (l : Ledger.State n)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (k : Input n) :=
  let before := memory c ctx s sc t
  match run x.file c ctx s l sc t d k with
  | none => (before,l)
  | some (r,z) => (applyWrites before r,z)

theorem execution (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (l : Ledger.State n) (t : Table) (d : Nat) (k : Input n) :
    run x.file c ctx s l sc t d k =
      (execute c ctx s l k).map (fun result => (expected k result.1,result.2)) := by
  rw [run,CodeBasketPrograms.refinement ok precision]
  unfold execute
  cases prepare c ctx s k with
  | none => rfl
  | some plan =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,expected]
    cases Ledger.run ctx.auth l plan.ops <;> rfl

theorem writeSet (ok : Checked x) (precision : Scales c sc)
    (ready : stage x.file c ctx s sc t d k = some out) :
    (out.writes.map Prod.fst).Nodup ∧
      out.writes.map Prod.fst = match k with
        | .deposit .. => [27,28,29,30,31,32,2,47]
        | .burn .. => [27,28,29,30,31,32,33,2]
        | .claimFees .. => [30,31,32]
        | .tolerance .. => [66] := by
  rw [CodeBasketPrograms.refinement ok precision] at ready
  obtain ⟨plan,_,rfl⟩ := Option.map_eq_some_iff.mp ready
  cases k <;> simp [expected,fields]

theorem stored (sc : Nat → Option Nat) (t : Table) (ready : prepare c ctx s k = some p) :
    applyWrites (memory c ctx s sc t) (expected k p) = memory c ctx p.book sc t := by
  funext key
  cases k <;> simp only [prepare] at ready <;> split at ready <;> try contradiction
  all_goals
    cases ready
    simp [applyWrites,memory,CodeBasketSteps.frame,CodeBasketEval.extended,CodeQuoteEval.context,
      expected,fields,depositPlan,burnPlan,claimPlan,N3x.claim,N3x.mint,N3x.redeem,List.lookup]
    repeat' first | rfl | (split <;> simp_all)

theorem success (ok : Checked x) (precision : Scales c sc)
    (accepted : run x.file c ctx s l sc t d k = some (out,m)) :
    ∃ p, execute c ctx s l k = some (p,m) ∧ out = expected k p ∧
      ctx.initialized ∧ ctx.assetOps ∧ Ledger.run ctx.auth l out.ops = some m ∧
      commit x c ctx s l sc t d k = (memory c ctx p.book sc t,m) ∧
      (∀ coin who, m.balance coin who + N3xExecution.charge c ctx s coin who k =
        l.balance coin who + N3xExecution.receipt c ctx s coin who k) ∧
      (∀ paid, N3xExecution.Invariant c s l paid →
        N3xExecution.Invariant c p.book m (paid + N3xExecution.collected k p)) := by
  have hit := accepted
  rw [execution ok precision] at hit
  obtain ⟨⟨p,z⟩,ran,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨ready,ledger⟩ := N3xExecution.executed.mp ran
  have allowed := N3xExecution.authorized ran
  exact ⟨p,ran,rfl,allowed.2,allowed.1,ledger,by simp [commit,accepted,stored sc t ready],
    N3xExecution.balances ran,fun _ prior => N3xExecution.advances prior ran⟩

theorem rollback (ok : Checked x) (precision : Scales c sc) {left right : List (Ledger.Op n)}
    {op : Ledger.Op n} (ready : stage x.file c ctx s sc t d k = some out)
    (split : out.ops = left ++ op :: right) (pre : Ledger.run ctx.auth l left = some m)
    (fail : Ledger.step ctx.auth m op = none) :
    run x.file c ctx s l sc t d k = none ∧
    commit x c ctx s l sc t d k = (memory c ctx s sc t,l) := by
  rw [CodeBasketPrograms.refinement ok precision] at ready
  obtain ⟨p,prepared,rfl⟩ := Option.map_eq_some_iff.mp ready
  have reject := (N3xExecution.rollback prepared (show p.ops = _ from split) pre fail).1
  simp [commit,execution ok precision,reject]

theorem noReplay (ok : Checked x) (precision : Scales c sc) {a : Fin n}
    (accepted : run x.file c ctx s l sc t d (.claimFees a) = some (out,m))
    (next : Context n) (recipient : Fin n) (u : Table) (e : Nat) :
    out.result = reserves s ∧ out.writes = [(30,0),(31,0),(32,0)] ∧
    ∃ p, execute c ctx s l (.claimFees a) = some (p,m) ∧ reserves p.book = 0 ∧
      run x.file c next p.book m sc u e (.claimFees recipient) = none := by
  obtain ⟨p,ran,rfl,_⟩ := success ok precision accepted
  obtain ⟨result,zero,again⟩ := N3xExecution.no_replay ran next recipient
  refine ⟨by simp [expected,result],?_,p,ran,zero,by simp [execution ok precision,again]⟩
  rw [← (N3xExecution.claim_iff.mp ran).2.1]
  rfl

end SoraSwap.CodeBasketSafety
