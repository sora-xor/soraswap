/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolLedger
import SoraSwap.FillRoute

/-!
Interpret a checked pool's list handle as the address of an allocated
fill buffer. The payment and fill models receive the same caller, vault,
directed pool and arguments. Recover each staged bin from the ordered
writes and the debit from the transfers, including partial fills.
-/
namespace SoraSwap.CodePoolFills
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodePoolLedger (Plan plan prepare)
open CodePoolWalk (trace)
open CodeQuoteEval (Inputs)
open CodeBinWalk (Trace)
open SwapExecution (Write execute)
open SwapFees (Inventory)
open SwapIntent (Venue)
open FillHeap (Heap Allocated)

variable {n : Nat} {x : Loaded} {v : Venue n} {e : Inputs} {i : Fin n}

def caller (v : Venue n) (i : Fin n) : FillRoute.Caller n :=
  ⟨v.asset true,v.asset false,i,v.vault⟩

def selector (v : Venue n) (full : Bool) : FillRoute.Selector :=
  if full then .direct v.base else .exact v.input

theorem aligned (v : Venue n) (i : Fin n) (full : Bool) :
    FillRoute.decode (FillRoute.entry (caller v i) (selector v full)) =
      some (full,v.pool.cfg.baseInput) := by
  cases full
  · rw [selector,ite_eq_right (by decide),FillRoute.generic]
    cases b : v.pool.cfg.baseInput <;>
      simp [caller,Venue.input,Venue.base,b,Ne.symm v.distinct]
  · exact FillRoute.selected _ _

def views (v : Venue n) (s : Inventory) (ws : List Write) :=
  fun k => some (FillBuffer.cursor v.pool.active ws,FillBuffer.applyFees v.pool s ws k)

def stage (v : Venue n) (i : Fin n) (s : Inventory) (a : Plan n) : FillRoute.Changes n :=
  ⟨(a.ops.map fun o => Ledger.debit i o.action).sum,a.result,views v s a.writes,a.ops⟩

theorem staged (different : i ≠ v.vault) (s : Inventory) (q used paid : Nat) :
    stage v i s (plan v i q (used,paid)) =
      FillRoute.result v.pool (caller v i) q used paid s := by
  have src : (caller v i).parties.source v.pool.cfg.baseInput = v.input := by
    unfold Venue.input Venue.base
    cases v.pool.cfg.baseInput <;> rfl
  have dst : (caller v i).parties.destination v.pool.cfg.baseInput = v.output := by
    unfold Venue.output Venue.base
    cases v.pool.cfg.baseInput <;> rfl
  simp only [stage,plan,FillRoute.result,src,dst,IndexedSwap.transfers,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Ledger.debit,ite_true,ite_eq_right different,
    Nat.add_zero]
  rfl

theorem agree (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (s : Inventory) (old : Heap)
    (region : Allocated (handle (trace v.pool q))) :
    (prepare x.file e v handle q m full).map (stage v i s) =
      FillRoute.prepare v.pool (caller v i) (selector v full) q m (handle (trace v.pool q)) s old := by
  rw [CodePoolLedger.prepared image snap]
  cases h : execute v.pool q m full with
  | none => rw [FillRoute.rejected (aligned v i full) h]; rfl
  | some pair =>
    obtain ⟨used,paid⟩ := pair
    have outside : (caller v i).vault ≠ (caller v i).actor := Ne.symm snap.distinct
    rw [FillRoute.proposed (aligned v i full) region snap.links h,ite_eq_right outside,
      Option.map_some,Option.map_some,staged snap.distinct]

/-- Reading the handle in register 6 recovers the entire ordered write list
    from a single published heap. The same heap supplies all projected bins. -/
theorem ordered (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (s : Inventory) (old : Heap)
    (region : Allocated (handle (trace v.pool q))) {a : Plan n}
    (ready : prepare x.file e v handle q m full = some a) :
    let base := handle (trace v.pool q)
    let d := stage v i s a
    FillRoute.prepare v.pool (caller v i) (selector v full) q m base s old = some d ∧
    ∃ memory, FillHeap.publish base (FillHeap.init base old) a.writes = some memory ∧
      FillHeap.Frame base a.writes.length old memory ∧
      ∀ r : FillReader.Reg, r 6 = .raw base →
        FillReader.collect memory r = some a.writes ∧
        FillPosting.project memory r v.pool s = d.reads := by
  dsimp only
  constructor
  · rw [← agree image snap handle q m full s old region,ready,Option.map_some]
  rw [CodePoolLedger.prepared image snap] at ready
  obtain ⟨pair,_,rfl⟩ := Option.map_eq_some_iff.mp ready
  obtain ⟨memory,published,rep,frame⟩ :=
    FillHeap.materialized v.pool q (handle (trace v.pool q)) old
  refine ⟨memory,published,frame,fun r ptr => ?_⟩
  have read := FillReader.records region ptr rep
  refine ⟨read,funext fun k => ?_⟩
  unfold FillPosting.project
  rw [FillPosting.saves.1,read]
  exact FillPosting.ordered _ _ _ _ _

/-- The opening inventory accounts for all prior writes. Only the suffix
    appended by this transaction can update the cursor or the LP pots. -/
theorem committed (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (s : Inventory) (old : Heap)
    (region : Allocated (handle (trace v.pool q)))
    (auth : Ledger.Admit n) (l : Ledger.State n) (prior : List Write) :
    let z := CodePoolLedger.commit auth l prior (prepare x.file e v handle q m full)
    FillRoute.commit auth (FillRoute.opening v.pool s l)
      (FillRoute.prepare v.pool (caller v i) (selector v full) q m (handle (trace v.pool q)) s old) =
      ⟨z.1,views v s (z.2.drop prior.length)⟩ := by
  rw [← agree image snap handle q m full s old region]
  cases prepare x.file e v handle q m full with
  | none =>
    simp only [Option.map_none,CodePoolLedger.commit,Option.bind_none,Option.getD_none,
      FillRoute.commit,List.drop_length]
    rfl
  | some a =>
    simp only [Option.map_some,CodePoolLedger.atomic,FillRoute.commit,stage,FillRoute.opening]
    cases Ledger.run auth l a.ops <;>
      simp only [Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,
        List.drop_length,List.drop_left] <;> rfl

end SoraSwap.CodePoolFills
