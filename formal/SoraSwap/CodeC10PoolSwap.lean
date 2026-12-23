/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Pool
import SoraSwap.CodePlanExecution
import SoraSwap.CodePoolLedger

/-!
Run the planner once, pass its actual handle to the posting interpreter,
and supply the same triple to the public call. Decode the two transfers
against the rows recovered by the reader. The transaction publishes
the fee inventory and cursor only after both ledger operations succeed.
-/
namespace SoraSwap.CodeC10PoolSwap
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodeC10Pool (Checked)
open CodeQuoteEval (Inputs)
open CodePoolExecution (Snapshot receipt)
open CodePoolPublic (request one)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open SwapIntent (Venue)
open SwapFees (Inventory Linked)
open SwapExecution (Pool execute posted)
open Ledger (State Admit)

def quotePlan (f : File) (p : Pool) (b : Nat) (old : Heap) : CodePoolEval.Planner :=
  fun q m full base => if base = p.cfg.baseInput then
    (CodePlanExecution.plan f p b q m full old).map Prod.fst else none

def post (f : File) (p : Pool) (b q m : Nat) (full : Bool) (old : Heap)
    (r : Reg) (stock : Inventory) := do
  let (triple,mem) ← CodePlanExecution.plan f p b q m full old
  let regs := FillReader.put r 6 (.raw triple.2.2)
  let rows ← CodeFillRun.execute f p.cfg.baseInput mem regs p.active stock
  return (triple,rows)

/-- A call consumes the computed result only for the request that produced it. -/
def respond (q m : Nat) (full base : Bool) (triple : Nat × Nat × Nat) : CodePoolEval.Planner :=
  fun a low allRows dir =>
    if a = q ∧ low = m ∧ allRows = full ∧ dir = base then some triple else none

variable {n : Nat} {x : Loaded} {b q m : Nat} {full : Bool} {p : Pool}
  {e : Inputs} {v : Venue n} {i : Fin n} {stock : Inventory}

def call (f : File) (e : Inputs) (v : Venue n) (q m : Nat) (full : Bool)
    (triple : Nat × Nat × Nat) :=
  let reply := respond q m full v.base triple
  if full then CodePoolEval.publicCall f e reply (if v.base then .base else .quoteSide) [q,m] none
  else CodePoolEval.publicCall f e reply .selected [v.input,q,m] none

def prepare (f : File) (e : Inputs) (v : Venue n) (b q m : Nat) (full : Bool)
    (old : Heap) (r : Reg) (stock : Inventory) := do
  let (triple,rows) ← post f v.pool b q m full old r stock
  let payment ← call f e v q m full triple
  let proposal ← CodePoolLedger.decode n (fun _ => b)
    {CodeBinWalk.stop q with changes := rows.rows} payment
  return (proposal,rows.cursor,rows.inventory)

def updated (p : Pool) (q : Nat) (s : Inventory) : Inventory :=
  fun k => SwapFees.replay p.cfg.baseInput k (posted p q) (s k)

def cursor (p : Pool) (q : Nat) := FillBuffer.cursor p.active (posted p q)

def commit (f : File) (e : Inputs) (v : Venue n) (b q m : Nat) (full : Bool)
    (old : Heap) (r : Reg) (stock : Inventory) (auth : Admit n) (l : State n) :=
  (do
    let (a,last,next) ← prepare f e v b q m full old r stock
    let paid ← Ledger.run auth l a.ops
    return (paid,last,next)).getD (l,v.pool.active,stock)

theorem quote (ok : Checked x) (valid : BinIndex.Valid p.ids p.active p.step)
    (region : Allocated b) (e : Inputs) (q m : Nat) (full : Bool) (old : Heap) :
    CodePoolEval.view x.file e (quotePlan x.file p b old) q (if p.cfg.baseInput then 1 else 0) m full =
      (execute p q m full).map fun pair => ⟨[pair.2],[]⟩ := by
  rw [CodePoolPublic.projected ok.programs,quotePlan,ite_eq_left rfl,
      CodePlanExecution.exactFile ok.planner ok.arithmetic region valid]
  cases execute p q m full <;> rfl

theorem postedRows (ok : Checked x) (valid : BinIndex.Valid p.ids p.active p.step)
    (region : Allocated b) (linked : Linked p stock) (q m : Nat) (full : Bool)
    (old : Heap) (r : Reg) :
    post x.file p b q m full old r stock =
      (execute p q m full).map fun pair =>
        (CodePoolDebit.attach b pair,CodeFillResult.expected p.cfg.baseInput b 0 p.active stock
            (posted p q)) := by
  rw [post,CodePlanExecution.exactFile ok.planner ok.arithmetic region valid]
  cases h : execute p q m full with
  | none => rfl
  | some pair =>
    obtain ⟨u,z⟩ := pair
    have report := SwapExecution.execution valid h
    have rep := (CodePlanHeap.produced region old report.capacity).rep
    have funds : CodeFillResult.Funded p.cfg.baseInput stock (posted p q) :=
      fun _ hit => CodeFillCredit.funded linked report hit
    have ptr : FillReader.put r 6 (.raw b) 6 = .raw b := rfl
    have read := (CodeC10Pool.posting ok region ptr rep p.active funds).1
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,CodePoolDebit.attach,read]
    rfl

theorem called (ok : Checked x) (snap : Snapshot v e i) (b : Nat)
    {used paid : Nat} (done : execute v.pool q m full = some (used,paid)) :
    call x.file e v q m full (used,paid,b) = some (receipt v i b (used,paid)) := by
  let reply := respond q m full v.base (used,paid,b)
  have expand : call x.file e v q m full (used,paid,b) =
      (CodePoolEval.settle x.file e reply (request e q m full v.base)).bind one := by
    cases full
    · simp only [call,Bool.false_eq_true,ite_false,CodePoolPublic.general ok.programs,
        CodePoolExecution.selected snap,Option.bind_some]
      rfl
    · exact CodePoolPublic.fixed ok.programs e _ q m v.base
  have arg : request e q m full v.base =
      CodePoolTransfers.args (e.field 0) (e.field 0) q m full v.base := rfl
  have agree : reply q m full v.base = some (used,paid,b) := by simp [reply,respond]
  rw [expand,arg,CodePoolTransfers.routed ok.programs,agree,Option.bind_some,
    CodePoolExecution.ordered snap b done,Option.bind_some]
  rfl

theorem prepared (ok : Checked x) (snap : Snapshot v e i)
    (region : Allocated b) (linked : Linked v.pool stock)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) :
    prepare x.file e v b q m full old r stock =
      (execute v.pool q m full).map fun pair =>
        (CodePoolLedger.plan v i q pair,cursor v.pool q,updated v.pool q stock) := by
  rw [prepare,postedRows ok snap.links region linked]
  cases h : execute v.pool q m full with
  | none => rfl
  | some pair =>
    obtain ⟨u,z⟩ := pair
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,CodePoolDebit.attach,called ok snap b h]
    have dec := CodePoolLedger.decoded v i q (u,z) (fun _ => b)
    exact congrArg (fun a => a.bind fun t => some (t,cursor v.pool q,updated v.pool q stock)) dec


def transfers (v : Venue n) (i : Fin n) (used paid : Nat) :=
  IndexedSwap.transfers v.input v.output i v.vault i used paid

theorem commitExact (ok : Checked x) (snap : Snapshot v e i)
    (region : Allocated b) (linked : Linked v.pool stock)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (auth : Admit n) (l : State n) :
    commit x.file e v b q m full old r stock auth l =
      ((execute v.pool q m full).bind fun pair =>
        (Ledger.run auth l (transfers v i pair.1 pair.2)).map fun next =>
          (next,cursor v.pool q,updated v.pool q stock)).getD (l,v.pool.active,stock) := by
  rw [commit,prepared ok snap region linked]
  cases execute v.pool q m full with
  | none => rfl
  | some pair =>
    simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,CodePoolLedger.plan,transfers]
    cases Ledger.run auth l (IndexedSwap.transfers v.input v.output i v.vault i pair.1 pair.2) <;> rfl

theorem rollback (ok : Checked x) (snap : Snapshot v e i)
    (region : Allocated b) (linked : Linked v.pool stock)
    (old : Heap) (r : Reg) (auth : Admit n) (l : State n)
    (failed : ∀ used paid, execute v.pool q m full = some (used,paid) →
      Ledger.run auth l (transfers v i used paid) = none) :
    commit x.file e v b q m full old r stock auth l = (l,v.pool.active,stock) := by
  rw [commitExact ok snap region linked]
  cases h : execute v.pool q m full with
  | none => rfl
  | some pair =>
    obtain ⟨u,z⟩ := pair
    simp only [Option.bind_some,failed u z h,Option.map_none,Option.getD_none]

theorem settlement (ok : Checked x) (snap : Snapshot v e i)
    (region : Allocated b) (linked : Linked v.pool stock)
    (old : Heap) (r : Reg) {auth : Admit n} {l next : State n} {used paid : Nat}
    (trade : execute v.pool q m full = some (used,paid))
    (sent : Ledger.run auth l (transfers v i used paid) = some next) :
    commit x.file e v b q m full old r stock auth l =
      (next,cursor v.pool q,updated v.pool q stock) ∧
    SwapExecution.Report v.pool q m used paid full ∧
    next.balance v.input i + used = l.balance v.input i ∧
    next.balance v.input v.vault = l.balance v.input v.vault +
      (SwapExecution.deposits v.pool q + SwapExecution.fees v.pool q) ∧
    next.balance v.output v.vault + SwapExecution.withdrawals v.pool q = l.balance v.output v.vault ∧
    next.balance v.output i = l.balance v.output i + paid ∧
    (∀ asset, next.supply asset = l.supply asset) ∧
    ∀ asset, asset ≠ v.input → asset ≠ v.output → next.balance asset = l.balance asset := by
  have distinct : v.input ≠ v.output := by
    unfold Venue.input Venue.output
    cases v.base
    · exact Ne.symm v.distinct
    · exact v.distinct
  refine ⟨?_,SwapExecution.settlement snap.links trade distinct
    (Ne.symm snap.distinct) (Ne.symm snap.distinct) sent⟩
  rw [commitExact ok snap region linked,trade,Option.bind_some]
  simp only [sent,Option.map_some,Option.getD_some]

end SoraSwap.CodeC10PoolSwap
