/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillContinuation
import SoraSwap.CodeFillResult

/-!
Retain the terminal state of every fee invocation. Even the combined
writes of all calls, encoded with arbitrary symbolic words, cannot
select different payment arguments or a different continuation.
-/
namespace SoraSwap.CodeFillSpills
open CodeImage (File)
open CodeQuoteIR (Cells Word)
open CodePoolIsolation (Allowed after changed)
open CodePoolMachine (resume trace)
open CodePoolABI (direction)
open CodeFillBlocks (capture Live)
open CodeFillContinuation (payments)
open CodeFillPost (step reserved Returned)
open CodePoolFeeFrame (replay Same)
open CodeFillRun (process execute Result)
open FillCredit (initial conditions State Cell)
open SwapFees (Inventory)
open SwapExecution (Write)
open FillHeap (Heap Allocated Represents)
open FillReader (Reg)

inductive Calls (f : File) (d : Bool) : Inventory → List Write → Inventory → List State → Prop
  | nil (s) : Calls f d s [] s []
  | cons {s w u v mid t ws ts} :
      reserved (capture f) d w s = some mid →
      replay (conditions w d mid true true) (CodeFillImage.read f).program initial 256 =
        some (.returned t.log,t) →
      Returned t → Same initial t →
      step (capture f) (CodeFillImage.read f) d w s = some v →
      Calls f d v ws u ts → Calls f d s (w::ws) u (t::ts)

def writes (encode : Cell → Word) (ts : List State) : Cells :=
  ts.reverse.flatMap fun t => changed initial t encode

variable {f : File} {d : Bool} {s u : Inventory} {ts : List State} {ws : List Write}

theorem recorded (image : CodeFillImage.Verified f) {k : Int} {b i : Nat} {z : Result}
    (run : process d b i k s ws = some z) : ∃ ts, Calls f d s ws z.inventory ts := by
  induction ws generalizing k i s z with
  | nil =>
    rw [process] at run
    cases run
    exact ⟨[],.nil s⟩
  | cons w ws ih =>
    rw [process] at run
    obtain ⟨v,one,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨last,rest,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    rw [← CodeFillPost.image image] at one
    obtain ⟨mid,t,store,fee,ret,same⟩ := CodeFillPost.resumed one
    obtain ⟨ts,tail⟩ := ih rest
    exact ⟨t::ts,.cons store fee ret same one tail⟩

theorem confined (calls : Calls f d s ws u ts) (encode : Cell → Word) :
    ts.length = ws.length ∧ Allowed (writes encode ts) := by
  induction calls with
  | nil => exact ⟨rfl,by simp [Allowed,writes]⟩
  | @cons _ _ _ _ _ t _ tail _ _ _ same _ _ ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    have eq : writes encode (t::tail) = writes encode tail ++ changed initial t encode := by
      simp [writes]
    rw [eq]
    intro x mem
    exact (List.mem_append.mp mem).elim (ih.2 x) (CodePoolIsolation.fee same encode x)

theorem resumed {x : CodePolicy.Loaded} (image : CodePoolBundle.Checked x)
    {b : Nat} {r : Reg} {m : Heap} {k : Int} {z : Result}
    (region : Allocated b) (ptr : r 6 = .raw b) (rep : Represents b m ws)
    (run : execute x.file d m r k s = some z) :
    ∃ st fuel ts, Live st ∧ Calls x.file d s ws z.inventory ts ∧ ts.length = ws.length ∧
      ∀ encode slots regs, Allowed slots →
        (resume (after st (writes encode ts ++ slots) regs)).bind
          (trace x.file direction fuel 6881) = some payments := by
  rw [CodeFillRun.readback image.posting region ptr rep] at run
  obtain ⟨ts,calls⟩ := recorded image.posting run
  obtain ⟨st,fuel,live,_,next⟩ := CodeFillContinuation.boundary image.programs
  refine ⟨st,fuel,ts,live,calls,(confined calls (fun _ => .unknown)).1,?_⟩
  intro encode slots regs allowed
  apply next
  intro a mem
  exact (List.mem_append.mp mem).elim ((confined calls encode).2 a) (allowed a)

end SoraSwap.CodeFillSpills
