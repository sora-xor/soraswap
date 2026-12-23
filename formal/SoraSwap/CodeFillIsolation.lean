/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillCommit
import SoraSwap.CodeFillBounds

/-!
The decoded proposal hides scratch registers, list placement and unused
heap words on every path. A failed quote or fee calculation produces no
proposal. Ledger admission then determines whether all effects commit.
The address trace is compared relative to each allocation.
-/
namespace SoraSwap.CodeFillIsolation
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodePoolWalk (trace)
open CodePoolFills (caller)
open CodeFillBounds (relative)
open CodeFillCommit (prepare)
open CodeFillPlan (reader)
open CodeBinWalk (Trace)
open CodeQuoteEval (Inputs)
open FillHeap (Allocated Heap)
open FillReader (Reg)
open FillRoute (commit opening)
open SwapExecution (Pool execute posted)
open SwapFees (Inventory)
open SwapIntent (Venue)
open Privacy (Secrets)

variable {n : Nat} {x y : Loaded} {v : Venue n} {i : Fin n} {e other : Inputs}

def amounts (p : Pool) (q m : Nat) (full : Bool) (s : Inventory) :=
  (execute p q m full).filter fun _ =>
    (posted p q).all fun w => decide (CodeFillCredit.Ready p.cfg.baseInput w s)

theorem outcome (d : Bool) (b : Nat) (k : Int) (s : Inventory) (ws : List SwapExecution.Write) :
    CodeFillRun.process d b 0 k s ws =
      if ws.all (fun w => decide (CodeFillCredit.Ready d w s)) then
        some (CodeFillResult.expected d b 0 k s ws) else none := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  split
  · rename_i funds
    exact (CodeFillResult.exact _ _ _).mpr ⟨funds,rfl⟩
  · rename_i denied
    cases status : CodeFillRun.process d b 0 k s ws with
    | none => rfl
    | some z => exact False.elim (denied ((CodeFillResult.exact _ _ _).mp status).1)

/-- Compute the same proposal from the public request and the starting
    books, with the fee domain check derived from the interleaved scan. -/
theorem prepared (image : Checked x) (snap : Snapshot v e i) (handle : Trace → Nat)
    (q m : Nat) (full : Bool) (old : Heap) (r : Reg) (s : Inventory)
    (region : Allocated (handle (trace v.pool q))) :
    prepare x.file e v i handle q m full old r s =
      (amounts v.pool q m full s).map fun pair =>
        FillRoute.result v.pool (caller v i) q pair.1 pair.2 s := by
  unfold prepare amounts
  cases price : execute v.pool q m full with
  | none =>
    rw [CodeFillPlan.rejected image snap handle old r s price]
    rfl
  | some pair =>
    obtain ⟨used,paid⟩ := pair
    rw [CodeFillPlan.filled image snap handle old r s price,CodeFillPlan.produced image region,
      outcome,Option.filter_some]
    split
    · simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,CodePoolLedger.decoded]
      rw [← CodePoolFills.staged snap.distinct s q used paid]
      rfl
    · rfl

theorem independent (left : Checked x) (right : Checked y)
    (a : Snapshot v e i) (b : Snapshot v other i)
    (first second : Trace → Nat) (q m : Nat) (full : Bool)
    (old fresh : Heap) (r t : Reg) (s : Inventory)
    (loc : Allocated (first (trace v.pool q))) (loc' : Allocated (second (trace v.pool q))) :
    prepare x.file e v i first q m full old r s =
      prepare y.file other v i second q m full fresh t s := by
  rw [prepared left a first q m full old r s loc,prepared right b second q m full fresh t s loc']

theorem committed (left : Checked x) (right : Checked y)
    (a : Snapshot v e i) (b : Snapshot v other i)
    (first second : Trace → Nat) (q m : Nat) (full : Bool)
    (old fresh : Heap) (r t : Reg) (s : Inventory)
    (loc : Allocated (first (trace v.pool q))) (loc' : Allocated (second (trace v.pool q)))
    (auth : Ledger.Admit n) (before : FillRoute.Snapshot n) :
    commit auth before (prepare x.file e v i first q m full old r s) =
      commit auth before (prepare y.file other v i second q m full fresh t s) := by
  rw [independent left right a b first second q m full old fresh r t s loc loc']

theorem hidden (files : Secrets → Loaded) (env : Secrets → Inputs)
    (handles : Secrets → Trace → Nat) (heap : Secrets → Heap) (regs : Secrets → Reg)
    (images : ∀ key, Checked (files key)) (same : ∀ key, Snapshot v (env key) i)
    (q m : Nat) (full : Bool) (s : Inventory)
    (region : ∀ key, Allocated (handles key (trace v.pool q)))
    (auth : Ledger.Admit n) (l : Ledger.State n) :
    let draft := fun key =>
      prepare (files key).file (env key) v i (handles key) q m full (heap key) (regs key) s
    let before := opening v.pool s l
    ∀ a b, draft a = draft b ∧ commit auth before (draft a) = commit auth before (draft b) := by
  intro draft before a b
  have eq : draft a = draft b := independent (images a) (images b) (same a) (same b)
    (handles a) (handles b) q m full (heap a) (heap b) (regs a) (regs b) s (region a) (region b)
  exact ⟨eq,congrArg (commit auth before) eq⟩

/-- At a row charging a fee, only the presence of a nonzero divisor can
    influence payment. No condition is needed on any other row. -/
def SameFeeDomain (p : Pool) (q : Nat) (s t : Inventory) :=
  ∀ w ∈ posted p q, w.fee ≠ 0 → (0 < (s w.key p.cfg.baseInput).total ↔
    0 < (t w.key p.cfg.baseInput).total)

theorem payment {p : Pool} {q : Nat} {s t : Inventory} (same : SameFeeDomain p q s t)
    (m : Nat) (full : Bool) :
    amounts p q m full s = amounts p q m full t := by
  have test : (posted p q).all (fun w => decide (CodeFillCredit.Ready p.cfg.baseInput w s)) =
      (posted p q).all (fun w => decide (CodeFillCredit.Ready p.cfg.baseInput w t)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true,decide_eq_true_eq,CodeFillCredit.Ready]
    constructor
    · intro funds w mem
      by_cases free : w.fee = 0
      · exact Or.inl free
      exact Or.inr ((same w mem free).mp ((funds w mem).resolve_left free))
    · intro funds w mem
      by_cases free : w.fee = 0
      · exact Or.inl free
      exact Or.inr ((same w mem free).mpr ((funds w mem).resolve_left free))
  simp only [amounts,test]

def transfers (a : FillRoute.Changes n) := (a.used,a.paid,a.ops)

/-- When other bins change, the visible payment and balances stay fixed
    under the same fee domain checks. At every unchanged bin the staged
    view and final view also agree, including rollback of a later leg. -/
theorem isolated (left : Checked x) (right : Checked y)
    (a : Snapshot v e i) (b : Snapshot v other i)
    (first second : Trace → Nat) (q m : Nat) (full : Bool)
    (old fresh : Heap) (r r' : Reg) (s t : Inventory)
    (loc : Allocated (first (trace v.pool q))) (loc' : Allocated (second (trace v.pool q)))
    (same : SameFeeDomain v.pool q s t) (auth : Ledger.Admit n) (l : Ledger.State n) :
    let one := prepare x.file e v i first q m full old r s
    let two := prepare y.file other v i second q m full fresh r' t
    let u := commit auth (opening v.pool s l) one
    let z := commit auth (opening v.pool t l) two
    one.map transfers = two.map transfers ∧ u.ledger = z.ledger ∧
      ∀ k, s k = t k →
        one.map (fun c => c.reads k) = two.map (fun c => c.reads k) ∧ u.views k = z.views k := by
  dsimp only
  rw [prepared left a first q m full old r s loc,prepared right b second q m full fresh r' t loc',
    payment same]
  cases amounts v.pool q m full t with
  | none => exact ⟨rfl,rfl,fun k eq => ⟨rfl,by simp [commit,opening,eq]⟩⟩
  | some pair =>
    simp only [Option.map_some,commit,opening,FillRoute.result]
    split
    all_goals
      refine ⟨rfl,rfl,fun k eq => ?_⟩
      simp only [SwapFees.post,eq,and_self]

theorem relocated {a b : Nat} (left : Checked x) (right : Checked y)
    (p : Pool) (q : Nat) (old fresh : Heap) (r t : Reg) (s : Inventory)
    (loc : Allocated a) (loc' : Allocated b) :
    (reader x.file p q old r s a).map (relative a) =
      (reader y.file p q fresh t s b).map (relative b) := by
  rw [CodeFillPlan.produced left loc,CodeFillPlan.produced right loc',outcome,outcome]
  split
  · have span (base len : Nat) : (CodeFillResult.addresses base 0 len).map (fun x => x-base) =
        List.range' 16 (4*len) 8 := by
      rw [CodeFillBounds.span]
      apply List.ext_getElem
      · simp
      · intro j hj bound
        rw [List.getElem_map,List.getElem_range',List.getElem_range']
        omega
    simp only [Option.map_some,relative,CodeFillResult.expected,span]
  · rfl

end SoraSwap.CodeFillIsolation
