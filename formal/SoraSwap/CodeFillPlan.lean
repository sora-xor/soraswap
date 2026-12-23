/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillResume
import SoraSwap.FillPublish
import SoraSwap.CodePoolLedger

/-!
Produce one physical list at the planned address, connect register 6
to that exact allocation and interpret the posting block before payment.
The caller may supply arbitrary old heap words and scratch registers.
-/
namespace SoraSwap.CodeFillPlan
open CodeImage (File)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot receipt)
open CodePoolWalk (trace)
open CodeBinWalk (Trace)
open CodeFillResult (Funded expected)
open CodeFillRun (Result)
open CodeQuoteEval (Inputs)
open FillHeap (Heap Allocated)
open FillReader (Reg)
open SwapExecution (Pool keys posted execute)
open SwapIntent (Venue)
open SwapFees (Inventory Linked)

def reader (f : File) (p : Pool) (q : Nat) (old : Heap) (r : Reg) (s : Inventory)
    (b : Nat) : Option Result := do
  let (_,_,m) ← FillPublish.walk p b (keys p q) q 0 (FillHeap.init b old)
  CodeFillRun.execute f p.cfg.baseInput m (FillReader.put r 6 (.raw b)) p.active s

def run {n : Nat} (f : File) (e : Inputs) (v : Venue n) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :=
  CodeFillResume.submit f e v handle q m full (reader f v.pool q old r s)

def changes (p : Pool) (q b : Nat) (s : Inventory) :=
  expected p.cfg.baseInput b 0 p.active s (posted p q)

variable {n : Nat} {x : Loaded} {v : Venue n} {i : Fin n} {e : Inputs}
  {p : Pool} {s : Inventory} {b q m used paid : Nat} {full : Bool}

theorem produced (image : Checked x) (region : Allocated b) (p : Pool) (q : Nat)
    (old : Heap) (r : Reg) (s : Inventory) :
    reader x.file p q old r s b = CodeFillRun.process p.cfg.baseInput b 0 p.active s (posted p q) := by
  have ptr : FillReader.put r 6 (.raw b) 6 = .raw b := rfl
  obtain ⟨mem,published,rep,_⟩ := FillPublish.consumer p q old region ptr s
  rw [reader,published,Option.bind_eq_bind,Option.bind_some]
  exact CodeFillRun.readback image.posting region ptr rep _ _ _

theorem applied (image : Checked x) (region : Allocated b) (old : Heap) (r : Reg)
    (funds : Funded p.cfg.baseInput s (posted p q)) :
    reader x.file p q old r s b = some (changes p q b s) := by
  rw [produced image region]
  exact (CodeFillResult.exact _ _ _).mpr ⟨funds,rfl⟩

theorem witness (linked : Linked p s) (report : SwapExecution.Report p q m used paid full) :
    Funded p.cfg.baseInput s (posted p q) :=
  fun _ mem => CodeFillCredit.funded linked report mem

theorem filled (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (old : Heap) (r : Reg) (s : Inventory)
    (ok : execute v.pool q m full = some (used,paid)) :
    let b := handle (trace v.pool q)
    run x.file e v handle q m full old r s =
      (reader x.file v.pool q old r s b).map (fun z => (receipt v i b (used,paid),z)) := by
  dsimp only
  rw [run,CodeFillResume.checked image snap,CodePoolExecution.executed image snap,ok,
    Option.map_some,Option.bind_some]
  simp only [CodeFillResume.project,receipt,Option.bind_eq_bind,Option.pure_def]
  cases reader x.file v.pool q old r s (handle (trace v.pool q)) <;> rfl

theorem rejected (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (old : Heap) (r : Reg) (s : Inventory)
    (fail : execute v.pool q m full = none) :
    run x.file e v handle q m full old r s = none := by
  rw [run,CodeFillResume.checked image snap,CodePoolExecution.executed image snap,fail]
  rfl

theorem complete (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (linked : Linked v.pool s)
    (region : Allocated (handle (trace v.pool q))) :
    let b := handle (trace v.pool q)
    run x.file e v handle q m full old r s =
      (execute v.pool q m full).map fun pair => (receipt v i b pair,changes v.pool q b s) := by
  dsimp only
  cases exec : execute v.pool q m full with
  | none => exact rejected image snap handle old r s exec
  | some pair =>
    obtain ⟨a,z⟩ := pair
    rw [filled image snap handle old r s exec,
      applied image region old r (witness linked (SwapExecution.execution snap.links exec))]
    rfl

end SoraSwap.CodeFillPlan
