/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanEnvironment
import SoraSwap.CodePlanSnapshot

/-!
Bind the two definition lookups to the exact asset identifiers in
the payment environment. Load the typed maps before evaluating the
private call. A failed load cannot produce a ledger proposal.
-/
namespace SoraSwap.CodePlanLoaded
open CodePlanSnapshot (Host load Matches)
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodeQuoteEval (Inputs)
open CodeImage (File)
open SwapIntent (Venue)
open SwapFees (Inventory)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open FillRoute (commit opening)
open Privacy (Secrets)

variable {n : Nat} {x : Loaded} {v : Venue n} {i : Fin n} {b : Nat} {e : Inputs} {h : Host}

structure Bound (h : Host) (v : Venue n) : Prop where
  base : h.asset 58 = v.asset true
  quote : h.asset 60 = v.asset false
  data : Matches h v.pool

def invoke {α : Type} (f : File) (e : Inputs) (h : Host) (v : Venue n)
    (use : SwapExecution.Pool → Option α) : Option α := do
  guard (h.asset 58 = e.field 58 ∧ h.asset 60 = e.field 60)
  use (← load f v.pool h)

def prepare (f : File) (e : Inputs) (h : Host) (v : Venue n) (i : Fin n)
    (b q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :
    Option (FillRoute.Changes n) :=
  invoke f e h v fun p => CodePlanSettlement.prepare f e {v with pool := p} i b q m full old r s

theorem used {α : Type} (use : SwapExecution.Pool → Option α) (snap : Snapshot v e i)
    (bound : Bound h v) {f : File} {p : SwapExecution.Pool} (ready : load f v.pool h = some p) :
    invoke f e h v use = use p := by
  simp only [invoke,ready,bound.base,bound.quote,snap.base,snap.quote,guard,and_self,
    ite_true,Option.bind_eq_bind,Option.pure_def,Option.bind_some]

theorem prepared (image : Checked x) (snap : Snapshot v e i) (region : Allocated b)
    (bound : Bound h v) (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory) :
    prepare x.file e h v i b q m full old r s =
      CodePlanSettlement.prepare x.file e v i b q m full old r s := by
  obtain ⟨read,step,ready,prices,links⟩ := CodePlanSnapshot.loaded image snap.links bound.data
  rw [prepare,used _ snap bound ready]
  have eq := CodePlanEnvironment.prepared (v := v) image region prices links e i q m full old r s
  unfold CodePlanEnvironment.replace at eq
  exact eq

theorem refused {f : File} (bad : h.asset 58 ≠ e.field 58 ∨ h.asset 60 ≠ e.field 60 ∨
    load f v.pool h = none) (i : Fin n) (b q m : Nat) (full : Bool)
    (old : Heap) (r : Reg) (s : Inventory) :
    prepare f e h v i b q m full old r s = none := by
  simp only [prepare,invoke,guard,Option.bind_eq_bind,Option.pure_def]
  split
  · rename_i same
    rw [(bad.resolve_left (fun ne => ne same.1)).resolve_left (fun ne => ne same.2)]
    rfl
  · rfl

theorem hidden (files : Secrets → Loaded) (env : Secrets → Inputs) (maps : Secrets → Host)
    (addr : Secrets → Nat) (heap : Secrets → Heap) (regs : Secrets → Reg)
    (images : ∀ key, Checked (files key)) (same : ∀ key, Snapshot v (env key) i)
    (bound : ∀ key, Bound (maps key) v) (region : ∀ key, Allocated (addr key))
    (q m : Nat) (full : Bool) (s : Inventory) (auth : Ledger.Admit n) (l : Ledger.State n) :
    let draft := fun key =>
      prepare (files key).file (env key) (maps key) v i (addr key) q m full (heap key) (regs key) s
    let before := opening v.pool s l
    ∀ a b, draft a = draft b ∧ commit auth before (draft a) = commit auth before (draft b) := by
  intro draft before a b
  have eq (k : Secrets) : draft k =
      CodeFillCommit.prepare (files k).file (env k) v i (fun _ => addr k) q m full
        (heap k) (regs k) s :=
    (prepared (images k) (same k) (region k) (bound k) q m full (heap k) (regs k) s).trans
      (CodePlanSettlement.prepared (images k) (same k) (region k) q m full (heap k) (regs k) s)
  rw [eq a,eq b]
  exact CodeFillIsolation.hidden files env (fun k _ => addr k) heap regs images same
    q m full s region auth l a b

end SoraSwap.CodePlanLoaded
