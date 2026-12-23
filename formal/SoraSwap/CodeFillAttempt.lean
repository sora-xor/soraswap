/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillBounds

/-!
Observe the payload reads even if a fee call refuses a row. The outer
option records failures of decoding or control flow. The inner option
is the result available for settlement. Erasure also works on malformed
input, without assuming that the heap represents a fill list.
-/
namespace SoraSwap.CodeFillAttempt
open CodeImage (File)
open CodeFillBlocks (Loop expected capture)
open CodeFillImage (Fees helpers Verified)
open CodeFillRun (Result scan process prepend execute)
open CodeFillCredit (Ready step)
open CodeFillResult (addresses)
open FillHeap (Allocated Represents Heap view)
open FillReader (Reg reads)
open SwapExecution (Write)
open SwapFees (Inventory)

abbrev Observation := List Nat × Option Result

def watch (a : Loop) (fees : Fees) (d : Bool) (m : Heap) (r : Reg)
    (k : Int) (s : Inventory) (fuel : Nat) : Option Observation := do
  let pc ← CodeFillRead.branch a r
  if pc = 6872 then
    guard (CodeFillRead.closed a)
    return ([], some ⟨k,s,[],[]⟩)
  guard (pc = 6809)
  match fuel with
  | 0 => none
  | fuel+1 =>
    let (loaded,xs,w) ← CodeFillRead.load a m r
    let some next := CodeFillPost.step a fees d w s | return (xs,none)
    let more ← CodeFillRead.advance a m loaded
    let (ys,out) ← watch a fees d m more w.key next fuel
    return (xs ++ ys,out.map (prepend w xs))

def observe (f : File) (d : Bool) (m : Heap) (r : Reg) (k : Int) (s : Inventory) := do
  let a := capture f
  let start ← CodeFillRead.start a m r
  watch a (CodeFillImage.read f) d m start k s 64

theorem erase (a : Loop) (fees : Fees) (d : Bool) (m : Heap) (r : Reg) (k : Int)
    (s : Inventory) (fuel : Nat) :
    (watch a fees d m r k s fuel).bind Prod.snd = scan a fees d m r k s fuel := by
  induction fuel generalizing r k s with
  | zero =>
    rw [watch,scan]
    cases CodeFillRead.branch a r with
    | none => rfl
    | some pc =>
      by_cases done : pc = 6872 <;> by_cases pass : CodeFillRead.closed a = true <;>
        simp [guard,done,pass] <;> rfl
  | succ fuel ih =>
    rw [watch,scan]
    cases CodeFillRead.branch a r with
    | none => rfl
    | some pc =>
      by_cases done : pc = 6872
      · cases CodeFillRead.closed a <;> simp [guard,done] <;> rfl
      by_cases dest : pc = 6809
      · simp only [Option.bind_eq_bind,Option.bind_some,dest,guard,ite_true,
          Option.pure_def]
        cases CodeFillRead.load a m r with
        | none => rfl
        | some data =>
          obtain ⟨l,xs,w⟩ := data
          simp only [Option.bind_some]
          cases CodeFillPost.step a fees d w s with
          | none => rfl
          | some u =>
            simp only [Option.bind_some]
            cases CodeFillRead.advance a m l with
            | none => rfl
            | some more =>
              simp only [Option.bind_some,← ih]
              cases watch a fees d m more w.key u fuel with
              | none => rfl
              | some pair =>
                obtain ⟨_,z⟩ := pair
                cases z <;> rfl
      · simp [guard,done,dest]; rfl

theorem erased (f : File) (d : Bool) (m : Heap) (r : Reg) (k : Int) (s : Inventory) :
    (observe f d m r k s).bind Prod.snd = execute f d m r k s := by
  simp only [observe,execute,Option.bind_eq_bind,Option.bind_assoc,erase]

def touched (d : Bool) (s : Inventory) : List Write → Nat
  | [] => 0
  | w::ws => if Ready d w s then 1 + touched d s ws else 1

variable {f : File} {b i n fuel : Nat} {d : Bool} {s u : Inventory} {w : Write}
  {ws : List Write} {m : Heap} {r : Reg}

theorem stable (one : step d w s = some u) (ws : List Write) :
    touched d u ws = touched d s ws := by
  induction ws with
  | nil => rfl
  | cons first rest ih =>
    simp only [touched,Ready,(CodeFillCredit.preserved one _ _).1,ih]

theorem traverse (region : Allocated b) (ready : FillReader.Ready r b i n)
    (small : n ≤ 64) (left : i + ws.length = n) (room : ws.length ≤ fuel)
    (data : FillBuffer.load (view b m n) i ws.length = some ws)
    (d : Bool) (k : Int) (s : Inventory) :
    watch expected helpers d m r k s fuel =
      some (addresses b i (touched d s ws),process d b i k s ws) := by
  induction ws generalizing r i k s fuel with
  | nil =>
    have last : i = n := by simpa using left
    subst i
    rw [watch.eq_def,CodeFillRead.test ready (by omega) small]
    simp [CodeFillRead.cursor.2,touched,addresses,process,guard]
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
      rw [watch,CodeFillRead.test ready (by omega) small]
      simp only [ite_eq_left live,Int.reduceEq,ite_false,guard,ite_true,Option.pure_def,
        Option.bind_eq_bind,Option.bind_some,read,CodeFillPost.canonical,advanced,process]
      cases stage : step d first s with
      | none =>
        have refuse : ¬ Ready d first s := by
          simpa [Ready] using (CodeFillCredit.failure d first s).mp stage
        rw [touched,ite_eq_right refuse]
        rfl
      | some u =>
        have tail := ih next (by omega) (by omega : last.length ≤ fuel) body first.key u
        rw [touched,ite_eq_left (CodeFillCredit.success.mp stage).1,Nat.add_comm 1,addresses]
        rw [stable stage last] at tail
        simp only [Option.bind_some,tail]
        cases process d b (i+1) first.key u last <;> rfl

theorem observed (ok : Verified f) (region : Allocated b) (ptr : r 6 = .raw b)
    (rep : Represents b m ws) (d : Bool) (k : Int) (s : Inventory) :
    observe f d m r k s = some (List.range' (b+16) (4*touched d s ws) 8,execute f d m r k s) := by
  obtain ⟨t,start,ready⟩ := CodeFillRead.initial ptr rep.count
  have seen := traverse region ready rep.live.2.1 (Nat.zero_add _)
    rep.live.2.1 (FillBuffer.exact_reads rep.live) d k s
  rw [CodeFillBounds.span,Nat.mul_zero,Nat.add_zero] at seen
  rw [CodeFillRun.readback ok region ptr rep]
  simp only [observe,ok.loop,ok.calls,start,Option.bind_eq_bind,Option.bind_some]
  exact seen

end SoraSwap.CodeFillAttempt
