/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePlanHeap
import SoraSwap.FillPublish

/-!
Retain the list stores from the interpreted push instructions before
applying them to the typed heap. A trap at PC 96 requires an empty
store log in FillPush.run. A zero-sized candidate skips the append.
-/
namespace SoraSwap.CodePlanWrites
open FillHeap (Heap Word Allocated Represents)
open FillPublish (Candidate values)
open FillPush (Cell Tests)
open FillShape (Stores applyStores)
open SwapExecution (Pool Write keys posted record writes)
open SwapArithmetic.Projection (offer plan)
open CodePlanHeap (stores produce Written)

def resolve (p : Pool) (x : Candidate) (b n : Nat) : Cell × Cell → Option (Nat × Word)
  | (.field k,.value .key) => some (b+n*32+k,.integer x.key)
  | (.field k,.value v) => do return (b+n*32+k,.quantity (← values p x v))
  | (.list,.next) => some (b,.raw (n+1))
  | _ => none

def tests (p : Pool) (x : Candidate) (n : Nat) : Tests :=
  ⟨decide (0 < x.gross),decide (0 < x.out),p.cfg.baseInput,decide (n < 64)⟩

def capture (p : Pool) (x : Candidate) (b : Nat) (m : Heap) :
    Option (Nat × Nat × Stores) := do
  let .raw n := m b | none
  let .accepted ops left paid ← FillPush.run FillPush.program (tests p x n) FillPush.initial 320
    | none
  return (← values p x left,← values p x paid,← ops.mapM (resolve p x b n))

variable {b i : Nat} {m : Heap} {x : Candidate} {ws : List Write}

theorem physical (p : Pool) (x : Candidate) (b i : Nat) :
    (FillPush.writes p.cfg.baseInput).mapM (resolve p x b i) =
      some (FillShape.writes b i (record p x.key x.gross x.out)) := by
  cases dir : p.cfg.baseInput <;>
    simp [FillPush.writes,FillShape.writes,record,dir,resolve,values,FillHeap.addr]

/-- Retaining the trace preserves even the intermediate heaps, before
    the count is stored. This compares the two store interpreters. -/
theorem prefixes (p : Pool) (x : Candidate) (b i n : Nat) (m : Heap) :
    ((FillPush.writes p.cfg.baseInput).take n).foldlM (FillPublish.write p x b i) m =
      some (applyStores m ((FillShape.writes b i (record p x.key x.gross x.out)).take n)) := by
  obtain _ | _ | _ | _ | _ | n := n <;>
    cases dir : p.cfg.baseInput <;>
    simp only [FillPush.writes,FillShape.writes,record,dir,List.take_succ_cons,List.take_nil] <;> rfl

theorem unpublished (p : Pool) (x : Candidate) (rep : Represents b m ws)
    (trade : 0 < x.gross ∧ 0 < x.out) (room : ws.length < 64)
    (n : Nat) (partialRow : n ≤ 4) :
    FillPush.run FillPush.program (tests p x ws.length) FillPush.initial 320 =
      some (.accepted (FillPush.writes p.cfg.baseInput) .less .more) ∧
    ∃ t, ((FillPush.writes p.cfg.baseInput).take n).foldlM (FillPublish.write p x b ws.length) m =
        some t ∧ t b = .raw ws.length ∧ t (b+8) = .raw 64 ∧
      ∀ k, k < ws.length → (FillReader.reads b k).map t = (FillReader.reads b k).map m := by
  constructor
  · simp [FillPush.trace,FillPush.expected,tests,trade.1,trade.2,room]
  have keep := CodePlanHeap.pending b ws.length (record p x.key x.gross x.out) m n partialRow
  refine ⟨_,prefixes p x b ws.length n m,(keep _ (by omega)).trans rep.count,
    (keep _ (by omega)).trans rep.capacity,?_⟩
  intro k live
  apply List.map_congr_left
  intro a hit
  apply keep
  simp [FillReader.reads,FillHeap.addr] at hit
  omega

theorem logged (p : Pool) (x : Candidate) (count : m b = .raw i) :
    capture p x b m =
      if 0 < x.gross ∧ 0 < x.out then
        if i < 64 then some (x.remaining-x.gross,x.accrued+x.out,
          FillShape.writes b i (record p x.key x.gross x.out)) else none
      else some (x.remaining,x.accrued,[]) := by
  simp only [capture,count,FillPush.trace,FillPush.expected,tests,Bool.and_eq_true,
    decide_eq_true_eq]
  split
  · split <;> simp [values,physical]
  · simp [values]

theorem applied (p : Pool) (x : Candidate) (rep : Represents b m ws) :
    FillPublish.step p x b m =
      (capture p x b m).map fun z => (z.1,z.2.1,applyStores m z.2.2) := by
  rw [FillPublish.one p x rep,logged p x rep.count]
  simp only [FillHeap.push,rep.count]
  split
  · split <;> rfl
  · rfl

theorem full (p : Pool) (rep : Represents b m ws) (capacity : ws.length = 64)
    (trade : 0 < x.gross ∧ 0 < x.out) :
    FillPush.run FillPush.program (tests p x ws.length) FillPush.initial 320 = some .trap ∧
    capture p x b m = none ∧ FillPublish.step p x b m = none := by
  rw [applied p x rep,logged p x rep.count,FillPush.trace]
  simp [tests,FillPush.expected,capacity,trade.1,trade.2]

theorem skipped (p : Pool) (rep : Represents b m ws) (skip : ¬ (0 < x.gross ∧ 0 < x.out)) :
    capture p x b m = some (x.remaining,x.accrued,[]) ∧
    FillPublish.step p x b m = some (x.remaining,x.accrued,m) := by
  rw [applied p x rep,logged p x rep.count,ite_eq_right skip]
  exact ⟨rfl,rfl⟩

def walk (p : Pool) (b : Nat) : List Int → Nat → Nat → Heap → Option (Nat × Nat × Stores)
  | [],left,paid,_ => some (left,paid,[])
  | k :: ks,left,paid,m => do
    let (gross,out) := offer p.cfg (p.read k) left
    let (r,a,ops) ← capture p ⟨k,gross,out,left,paid⟩ b m
    let (last,total,tail) ← walk p b ks r a (applyStores m ops)
    return (last,total,ops ++ tail)

/-- The list order is the order in which positive trades were visited.
    The recursive call reads the new count from the updated heap. -/
theorem collected (p : Pool) (ks : List Int) (left paid : Nat) (rep : Represents b m ws)
    (room : ws.length + (writes p ks left).length ≤ 64) :
    let totals := plan p.cfg (ks.map p.read) left
    walk p b ks left paid m =
      some (totals.remaining,paid + totals.output,stores b ws.length (writes p ks left)) := by
  induction ks generalizing left paid m ws with
  | nil => rfl
  | cons k ks ih =>
    rw [writes] at room
    simp only [walk,List.map_cons,plan,writes]
    cases trade : offer p.cfg (p.read k) left with
    | mk gross out =>
      rw [trade] at room
      simp only [logged p _ rep.count]
      by_cases positive : 0 < gross ∧ 0 < out
      · simp only [positive,and_self,ite_true,List.length_cons] at room
        have space : ws.length < 64 := by omega
        obtain ⟨t,pushed,next,_⟩ := FillHeap.appended rep space (record p k gross out)
        simp [FillHeap.push,rep.count,space] at pushed
        subst t
        have tail := ih (left-gross) (paid+out) next (by simp; omega)
        simp only [List.length_append,List.length_singleton] at tail
        simp only [positive,and_self,space,ite_true,Option.bind_eq_bind,Option.bind_some,stores]
        change (do
          let (last,total,rest) ← walk p b ks (left-gross) (paid+out)
            (FillHeap.commit b m ws.length (record p k gross out))
          return (last,total,FillShape.writes b ws.length (record p k gross out) ++ rest)) = _
        rw [tail]
        simp [Nat.add_assoc]
      · simp only [positive,ite_false] at room
        simp [positive,applyStores,ih left paid rep room]

theorem planned (p : Pool) (amount : Nat) (old : Heap) (region : Allocated b) :
    let totals := plan p.cfg ((keys p amount).map p.read) amount
    let ws := posted p amount
    FillPublish.walk p b (keys p amount) amount 0 (FillHeap.init b old) =
      some (totals.remaining,totals.output,produce b old ws) ∧
    Written b old ws (produce b old ws) ∧
    walk p b (keys p amount) amount 0 (FillHeap.init b old) =
      some (totals.remaining,totals.output,stores b 0 ws) := by
  obtain ⟨_,_,len,bound,_⟩ := FillBuffer.planned p amount (fun _ => none)
  have room : (posted p amount).length ≤ 64 := by omega
  have stored := CodePlanHeap.produced region old room
  have init := FillHeap.empty b old
  refine ⟨?_,stored,?_⟩
  · rw [FillPublish.scan _ _ _ _ init,FillHeap.factor]
    have pub := stored.published
    unfold posted at pub
    simp [pub,posted]
  · simpa [posted] using collected p (keys p amount) amount 0 init (by simpa [posted] using room)

end SoraSwap.CodePlanWrites
