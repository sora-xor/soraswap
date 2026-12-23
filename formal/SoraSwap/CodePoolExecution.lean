/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolWalk
import SoraSwap.CodePoolTransfers
import SoraSwap.SwapIntent

/-!
Agreement for an admitted caller on a fixed directed venue. The
public asset-selected method can debit less than requested. The
direction-specific entrypoints debit the full input or abort.
-/
namespace SoraSwap.CodePoolExecution
open CodePolicy (Loaded)
open CodeImage (File)
open CodeQuoteEval (Inputs)
open CodePoolBundle (Checked)
open CodePoolEval (Receipt publicCall view)
open CodePoolPublic (one request)
open CodeBinWalk (Trace)
open CodePoolWalk (planner trace)
open SwapIntent (Venue)
open SwapExecution (execute)

variable {n : Nat} {x : Loaded} {v : Venue n} {e : Inputs} {i : Fin n}
  {q m used paid : Nat} {full : Bool}

structure Snapshot (v : Venue n) (e : Inputs) (i : Fin n) : Prop where
  caller : e.field 0 = i.val
  vault : e.field 15 = v.vault.val
  base : e.field 58 = v.asset true
  quote : e.field 60 = v.asset false
  distinct : i ≠ v.vault
  links : BinIndex.Valid v.pool.ids v.pool.active v.pool.step

def submit (f : File) (e : Inputs) (v : Venue n) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) :=
  let p := planner f e v.pool handle
  if full then publicCall f e p (if v.base then .base else .quoteSide) [q,m] none
  else publicCall f e p .selected [v.input,q,m] none

def receipt (v : Venue n) (i : Fin n) (id : Nat) (pair : Nat × Nat) : Receipt :=
  ⟨[pair.2],[.fills id,.transfer 4310 i.val v.vault.val v.input pair.1,
    .transfer 4310 v.vault.val i.val v.output pair.2]⟩

theorem selected (snap : Snapshot v e i) :
    CodePoolPublic.selected e v.input = some v.base := by
  rw [CodePoolPublic.selected,snap.base,snap.quote,Venue.input]
  cases v.base <;> simp [v.distinct]

theorem quoted (image : Checked x) (valid : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (e : Inputs) (handle : Trace → Nat) (q m : Nat) (full : Bool) :
    view x.file e (planner x.file e v.pool handle) q (if v.base then 1 else 0) m full =
      (execute v.pool q m full).map fun pair => ⟨[pair.2],[]⟩ := by
  rw [CodePoolPublic.projected image.programs]
  simp only [planner,Venue.base,ite_true,CodePoolWalk.exact image e valid]
  cases execute v.pool q m full <;> rfl

theorem ordered (snap : Snapshot v e i) (handle : Nat)
    (ok : execute v.pool q m full = some (used,paid)) :
    CodePoolTransfers.legs e (e.field 0) (e.field 0) v.base (used,paid,handle) =
      some (receipt v i handle (used,paid)) := by
  obtain ⟨_,_,_,pos,_,_,positive,_⟩ := SwapArithmetic.accepted ok
  have different : i.val ≠ v.vault.val := fun eq => snap.distinct (Fin.ext eq)
  rw [snap.caller]
  cases h : v.base <;>
    simp [CodePoolTransfers.legs,CodePoolTransfers.send,snap.vault,snap.base,snap.quote,
      different,Ne.symm different,pos,positive,receipt,Venue.input,Venue.output,h]

theorem expanded (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) :
    submit x.file e v handle q m full =
      (CodePoolEval.settle x.file e (planner x.file e v.pool handle)
        (request e q m full v.base)).bind one := by
  cases full
  · simp only [submit,Bool.false_eq_true,ite_false,CodePoolPublic.general image.programs,
      selected snap,Option.bind_some]
  · exact CodePoolPublic.fixed image.programs e _ q m v.base

theorem executed (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) :
    submit x.file e v handle q m full =
      (execute v.pool q m full).map (receipt v i (handle (trace v.pool q))) := by
  rw [expanded image snap]
  have sameArgs : request e q m full v.base =
      CodePoolTransfers.args (e.field 0) (e.field 0) q m full v.base := rfl
  rw [sameArgs,CodePoolTransfers.routed image.programs]
  have same : v.base = v.pool.cfg.baseInput := rfl
  rw [planner,ite_eq_left same,CodePoolWalk.exact image e snap.links]
  cases h : execute v.pool q m full with
  | none => rfl
  | some pair =>
    obtain ⟨u,r⟩ := pair
    rw [Option.map_some,Option.bind_some,CodePoolDebit.attach,ordered snap _ h,Option.bind_some]
    simp [one,receipt]

end SoraSwap.CodePoolExecution
