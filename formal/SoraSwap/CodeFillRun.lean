/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillPost

/-!
Execute the read, posting, fee call and increment in that order in each
iteration. The reader runs on the published list, with the current bin
inventory carried between calls. A failed iteration has no result.
-/
namespace SoraSwap.CodeFillRun
open CodeImage (File)
open CodeFillBlocks (Loop capture expected)
open CodeFillImage (Fees helpers Verified)
open FillHeap (Heap Allocated Represents view)
open FillReader (Reg Ready reads)
open SwapExecution (Write)
open SwapFees (Inventory)

structure Result where
  cursor : Int
  inventory : Inventory
  rows : List Write
  addresses : List Nat

def prepend (w : Write) (xs : List Nat) (z : Result) : Result :=
  {z with rows := w :: z.rows, addresses := xs ++ z.addresses}

def scan (a : Loop) (fees : Fees) (d : Bool) (m : Heap) (r : Reg)
    (k : Int) (s : Inventory) (fuel : Nat) : Option Result := do
  let pc ← CodeFillRead.branch a r
  if pc = 6872 then
    guard (CodeFillRead.closed a)
    return ⟨k,s,[],[]⟩
  guard (pc = 6809)
  match fuel with
  | 0 => none
  | fuel+1 =>
    let (loaded,xs,w) ← CodeFillRead.load a m r
    let next ← CodeFillPost.step a fees d w s
    let more ← CodeFillRead.advance a m loaded
    return prepend w xs (← scan a fees d m more w.key next fuel)

def execute (f : File) (d : Bool) (m : Heap) (r : Reg) (k : Int) (s : Inventory) : Option Result := do
  let a := capture f
  let start ← CodeFillRead.start a m r
  scan a (CodeFillImage.read f) d m start k s 64

def process (d : Bool) (b : Nat) : Nat → Int → Inventory → List Write → Option Result
  | _,k,s,[] => some ⟨k,s,[],[]⟩
  | i,_,s,w::ws => do
    let u ← CodeFillCredit.step d w s
    return prepend w (reads b i) (← process d b (i+1) w.key u ws)

variable {f : File} {m : Heap} {r : Reg} {b i n fuel : Nat} {ws : List Write}

theorem traverse (region : Allocated b) (ready : Ready r b i n)
    (small : n ≤ 64) (left : i + ws.length = n) (room : ws.length ≤ fuel)
    (data : FillBuffer.load (view b m n) i ws.length = some ws)
    (d : Bool) (k : Int) (s : Inventory) :
    scan expected helpers d m r k s fuel = process d b i k s ws := by
  induction ws generalizing r i k s fuel with
  | nil =>
    have last : i = n := by simpa using left
    subst i
    rw [scan.eq_def,CodeFillRead.test ready (by omega) small]
    simp [CodeFillRead.cursor.2,process,guard]
  | cons w rest ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      simp only [List.length_cons] at left room data
      have live : i < n := by omega
      have bound : i < 64 := by omega
      rw [FillBuffer.load] at data
      obtain ⟨first,head,tail⟩ := Option.bind_eq_some_iff.mp data
      obtain ⟨last,body,pair⟩ := Option.bind_eq_some_iff.mp tail
      obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj pair)
      rw [FillBuffer.read,ite_eq_left (show i < (view b m n).count ∧ i < 64 from ⟨live,bound⟩)] at head
      obtain ⟨loaded,read,stay⟩ := CodeFillRead.fetch region ready bound head
      obtain ⟨more,advanced,next⟩ := CodeFillRead.next stay bound m
      rw [scan,CodeFillRead.test ready (by omega) small]
      simp only [ite_eq_left live,Int.reduceEq,ite_false,guard,ite_true,Option.pure_def,
        Option.bind_eq_bind,Option.bind_some,read,CodeFillPost.canonical,advanced,process]
      cases stage : CodeFillCredit.step d first s with
      | none => rfl
      | some u =>
        have tail := ih next (by omega) (by omega : last.length ≤ fuel) body first.key u
        simp only [Option.bind_some,tail]

theorem readback (ok : Verified f) (region : Allocated b)
    (ptr : r 6 = .raw b) (rep : Represents b m ws) (d : Bool) (k : Int) (s : Inventory) :
    execute f d m r k s = process d b 0 k s ws := by
  obtain ⟨t,start,ready⟩ := CodeFillRead.initial ptr rep.count
  simp only [execute,ok.loop,ok.calls,start,Option.bind_eq_bind,Option.bind_some]
  exact traverse region ready rep.live.2.1 (Nat.zero_add _)
    rep.live.2.1 (FillBuffer.exact_reads rep.live) d k s

end SoraSwap.CodeFillRun
