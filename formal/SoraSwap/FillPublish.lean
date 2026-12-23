/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillPush

/-! Interpret the observed stores and compose them with the compiled reader. -/
namespace SoraSwap.FillPublish

open FillPush (Data Cell Tests)
open FillHeap (Heap Word Represents)
open SwapExecution (Pool Write keys posted record)
open SwapArithmetic.Projection (reserveIn reserveOut adjusted offer plan)

structure Candidate where
  key : Int
  gross : Nat
  out : Nat
  remaining : Nat
  accrued : Nat

def values (p : Pool) (x : Candidate) : Data → Option Nat
  | .newIn => some (reserveIn p.cfg (p.read x.key) + adjusted p.cfg x.gross)
  | .newOut => some (reserveOut p.cfg (p.read x.key) - x.out)
  | .fee => some (x.gross - adjusted p.cfg x.gross)
  | .less => some (x.remaining - x.gross)
  | .more => some (x.accrued + x.out)
  | .priorLeft => some x.remaining
  | .priorPaid => some x.accrued
  | _ => none

def write (p : Pool) (x : Candidate) (base n : Nat) (h : Heap) : Cell × Cell → Option Heap
  | (.field k,.value .key) => some (FillHeap.store h (base+n*32+k) (.integer x.key))
  | (.field k,.value v) => do
    return FillHeap.store h (base+n*32+k) (.quantity (← values p x v))
  | (.list,.next) => some (FillHeap.store h base (.raw (n+1)))
  | _ => none

/-- Instantiation of count and stride uses the allocated-region and
    live-count invariants from FillHeap.address. Arithmetic primitives
    use the same typed interpretations as SwapArithmetic. -/
def step (p : Pool) (x : Candidate) (base : Nat) (h : Heap) : Option (Nat × Nat × Heap) := do
  let .raw n := h base | none
  let tests : Tests := ⟨decide (0 < x.gross), decide (0 < x.out), p.cfg.baseInput, decide (n < 64)⟩
  let .accepted stores r a ← FillPush.run FillPush.program tests FillPush.initial 320 | none
  let next ← stores.foldlM (write p x base n) h
  return (← values p x r,← values p x a,next)

variable {p : Pool} {x : Candidate} {base : Nat} {h : Heap} {ws : List Write}

theorem one (p : Pool) (x : Candidate) (ok : Represents base h ws) :
    step p x base h =
      if 0 < x.gross ∧ 0 < x.out then
        (FillHeap.push base h (record p x.key x.gross x.out)).map fun t =>
          (x.remaining-x.gross,x.accrued+x.out,t)
      else some (x.remaining,x.accrued,h) := by
  unfold step
  rw [ok.count]
  simp only [FillPush.trace, FillPush.expected, Bool.and_eq_true,
    decide_eq_true_eq,FillHeap.push,ok.count]
  by_cases trade : 0 < x.gross ∧ 0 < x.out
  · by_cases room : ws.length < 64
    · cases dir : p.cfg.baseInput <;>
        simp [trade,room,FillPush.writes,List.foldlM,write,values,record,dir,
          FillHeap.commit,FillHeap.row,FillHeap.addr]
    · simp [trade,room]
  · simp [trade,List.foldlM,values]

def walk (p : Pool) (base : Nat) : List Int → Nat → Nat → Heap → Option (Nat × Nat × Heap)
  | [],remaining,accrued,h => some (remaining,accrued,h)
  | key :: ks,remaining,accrued,h => do
    let (gross,out) := offer p.cfg (p.read key) remaining
    let (r,a,t) ← step p ⟨key,gross,out,remaining,accrued⟩ base h
    walk p base ks r a t

theorem scan (p : Pool) (ks : List Int) (left prior : Nat) (ok : Represents base h ws) :
    walk p base ks left prior h =
      (FillHeap.walk p base ks left h).map fun z => (z.1,prior+z.2.1,z.2.2) := by
  induction ks generalizing ws h left prior with
  | nil => simp [walk,FillHeap.walk]
  | cons k ks ih =>
    rw [walk,FillHeap.walk]
    cases offer p.cfg (p.read k) left with
    | mk gross out =>
      simp only [one p _ ok]
      by_cases trade : 0 < gross ∧ 0 < out
      · rw [ite_eq_left trade,ite_eq_left trade]
        by_cases room : ws.length < 64
        · obtain ⟨t,pushed,valid,_⟩ := FillHeap.appended ok room (record p k gross out)
          simp only [pushed,Option.map_some,Option.bind_eq_bind,Option.bind_some]
          rw [ih _ _ valid]
          cases FillHeap.walk p base ks (left-gross) t <;> simp [Nat.add_assoc]
        · simp [FillHeap.push,ok.count,room]
      · simp [trade,ih _ _ ok]

/-- One memory image works for the compiled store and load projections
    and for all bins in the fee replay, for arbitrary old heap contents. -/
theorem consumer (p : Pool) (amount : Nat) (old : Heap) (region : FillHeap.Allocated base)
    {r : FillReader.Reg} (ptr : r 6 = .raw base) (s : SwapFees.Inventory) :
    let totals := plan p.cfg ((keys p amount).map p.read) amount
    ∃ t, walk p base (keys p amount) amount 0 (FillHeap.init base old) =
        some (totals.remaining,totals.output,t) ∧
      Represents base t (posted p amount) ∧
      FillReader.collect t r = some (posted p amount) ∧
      ∀ k, FillPosting.project t r p s k =
        some (FillBuffer.cursor p.active (posted p amount),SwapFees.post p amount s k) := by
  obtain ⟨t,stored,valid,_⟩ := FillHeap.materialized p amount base old
  obtain ⟨t',eq,applied⟩ := FillPosting.plan p amount region ptr old s
  rw [stored] at eq
  cases eq
  refine ⟨t,?_,valid,FillReader.records region ptr valid,applied⟩
  rw [scan _ _ _ _ (FillHeap.empty _ _),FillHeap.factor]
  unfold posted at stored
  simp [stored]

end SoraSwap.FillPublish
