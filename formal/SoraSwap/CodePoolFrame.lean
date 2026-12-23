/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolMachine

/-!
checked_swap_debit is inlined in swap_plan. Recover the argument
spills and callee saves at entry. Model the intervening computation
by its live-out data and preserve only the saved slots. The final
block must check each guard and return the three words in order.
-/
namespace SoraSwap.CodePoolFrame
open CodeImage (File text)
open CodeFlow (fetch)
open CodeC10Control (instruction)
open CodeQuoteIR (State Word get top initial)
open CodePoolMachine (Program trace)
open CodePoolABI (plan)

def entry (f : File) : Nat → Nat → State → Option State
  | 0,_,_ => none
  | fuel+1,pc,s => do
    if pc = 7156 then return s
    let t := text f
    guard (pc < t.size)
    let .next := instruction t pc | none
    entry f fuel (pc+1) (← CodeC10Router.ordinary f plan s (fetch t pc))

def frame := top - plan.bytes

def kept : List (Nat × Word) :=
  [(0,.saved 1),(16,.output),(24,.value (.arg 0)),(32,.value (.arg 1)),
    (40,.value (.arg 2)),(48,.value (.arg 3))] ++
    [2,3,4,5,6,7,8,9,23,24].zipIdx.map fun (r,i) => (248+8*i,.saved r)

def ready (s : State) :=
  decide (s.reg 31 = .frame frame ∧ s.out = []) &&
    kept.all (fun (n,w) => decide (get s.stack (frame+n) = w))

/-- The debit epilogue receives the unspent amount in r20, total
    payout at +136 and the ordered fills at +88. The public arguments
    occupy slots 0..3. Slots 4..6 name the three loop outputs. -/
def resume (s : State) : State :=
  ⟨[(31,.frame frame),(20,.value (.arg 4))],
   [(frame+136,.value (.arg 5)),(frame+88,.value (.arg 6))] ++
    kept.map (fun (n,_) => (frame+n,get s.stack (frame+n))),[]⟩

def extract (f : File) : Option Program := do
  guard (CodePoolABI.allocated f plan)
  let s ← entry f 26 plan.root initial
  guard (ready s)
  trace f plan 80 7388 (resume s)

def used := CodeQuoteIR.Expr.sub (.arg 0) (.arg 4)

def payout : Program :=
  .branch (.le (.arg 1) (.arg 5)) (.done [used,.arg 5,.arg 6]) (.abort 31)

def expected : Program :=
  .branch (.lt (.num 0) used)
    (.branch (.intEq (.arg 2) (.num 1))
      (.branch (.eq used (.arg 0)) payout (.abort 30)) payout)
    (.abort 29)

theorem live {f : File} (ok : extract f = some expected) :
    ∃ s, entry f 26 plan.root initial = some s ∧ s.reg 31 = .frame frame ∧ s.out = [] ∧
      (∀ n w, (n,w) ∈ kept → get s.stack (frame+n) = w) ∧
      trace f plan 80 7388 (resume s) = some expected := by
  simp only [extract,guard,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,s,e,_,g,program⟩ := ok
  have good : ready s = true := by split at g <;> simp_all
  obtain ⟨reg,equal⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
  exact ⟨s,e,reg,equal,fun n w mem =>
    of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 (n,w) mem),program⟩

end SoraSwap.CodePoolFrame
