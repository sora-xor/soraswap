/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowFootprint
import SoraSwap.CodeEscrowJournal

/-!
Decode the return registers, including the sum of accepted and
refunded slots. The condition code is public. Adaptive queries can
use the returned values to choose both the next key and when to stop.
-/
namespace SoraSwap.CodeEscrowRead
open CodeEscrowMachine (Cell Result)
open CodeEscrowSelect (Frame base stored select)
open CodeEscrowDecode (inspect)
open EscrowExecution (Context Call)
open EscrowExecution.Projection (status)
open Escrow (Config State Row)
open CodePolicy (Loaded)

variable {n : Nat} {x : Loaded}

def slots : Option (Escrow.Receipt n) → Nat × Nat
  | none => (0,0)
  | some ⟨_,t,.accepted ..⟩ | some ⟨_,t,.filled ..⟩ => (t,0)
  | some ⟨_,t,_⟩ => (0,t)

def value (f : Frame n) : Cell → Option Nat
  | .calc 0x10105 (.field 19) (.field 28) => f.row.map fun r =>
      (slots r.result).1 + (slots r.result).2
  | .calc 0x10105 (.lit 13) (.lit 13) => some 0
  | v => (CodeEscrowGuards.number f v).map Int.toNat

def cells (r : Result) := match r.final with
  | .returned vs => some vs
  | .aborted .. => none

def numbers (file : CodeImage.File) (f : Frame n) := do
  let vs ← (inspect file f).bind cells
  vs.mapM (value f)

def config (file : CodeImage.File) (f : Frame n) : Option (Fin n) := do
  let [a] ← (inspect file f).bind cells | none
  CodeEscrowGuards.account f a

def query (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n) (i : Nat) :=
  numbers file (base c ctx s i .state)

def publicRow : Option (Row n) → List Nat
  | none => [0,0,0,0,0,0]
  | some r => [1,r.terms.amount,r.terms.expiry,(stored r).2,status r.result,
      (r.result.map (·.slot)).getD 0]

theorem fixed (ok : CodeEscrowImage.Checked x) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) :
    config x.file (base c ctx s i .config) = some c.custody ∧
    numbers x.file (base c ctx s i .main) = some [1] := by
  simp only [config,numbers,inspect,CodeEscrowGuards.actual ok]
  exact ⟨rfl,rfl⟩

theorem read (ok : CodeEscrowImage.Checked x) (c : Config n) (ctx : Context n)
    (s : State n) (i : Nat) :
    query x.file c ctx s i = some (publicRow (s.book i)) := by
  rw [query,numbers,inspect,CodeEscrowGuards.actual ok]
  cases hit : s.book i with
  | none => simp only [select,base,hit]; rfl
  | some r =>
    obtain ⟨o,b,u⟩ := r
    cases u with
    | none => simp only [select,base,hit]; rfl
    | some u =>
      obtain ⟨a,t,m⟩ := u
      cases m <;> simp only [select,base,hit] <;> first | rfl |
        simp [CodeEscrowSpec.spec,CodeEscrowSpec.view,cells,value,
          CodeEscrowGuards.number,slots,publicRow]

theorem display {c : Config n} {ctx : Context n} {s : State n} {i : Nat}
    {op : Call n} {out : EscrowExecution.Result n}
    (ok : CodeEscrowImage.Checked x) (localRow : CodeEscrowCommit.Local s i)
    (ran : CodeEscrowCommit.execute x.file c ctx s i op = some out) :
    ∃ f p, CodeEscrowSelect.input c ctx s i op = some f ∧
      CodeEscrowDecode.preview x.file f = some p ∧
      query x.file c ctx out.state i = some (publicRow (some p.row)) ∧
      p.result = CodeEscrowJournal.returned p.row := by
  obtain ⟨f,q,got,_,pre,_,saved,_,result,_⟩ := CodeEscrowJournal.recorded ok localRow ran
  exact ⟨f,q,got,pre,by rw [read ok,saved],result⟩

inductive Plan where
  | stop
  | ask (i : Nat) (next : List Nat → Plan)

def collect (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n) :
    Plan → Option (List (Nat × List Nat))
  | .stop => some []
  | .ask i next => do
    let row ← query file c ctx s i
    return (i,row) :: (← collect file c ctx s (next row))

theorem adaptive (ok : CodeEscrowImage.Checked x) (c d : Config n)
    (ctx other : Context n) (s t : State n)
    (same : ∀ i, publicRow (s.book i) = publicRow (t.book i)) (questions : Plan) :
    collect x.file c ctx s questions = collect x.file d other t questions := by
  induction questions with
  | stop => rfl
  | ask i next ih => simp only [collect,read ok,same,ih]

end SoraSwap.CodeEscrowRead
