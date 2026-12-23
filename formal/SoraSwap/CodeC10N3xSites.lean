/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xMachine

/-!
Check both arms of every extracted quote branch starting immediately
after the verified prologue. Classify stack accesses, identify external
loads, and rule out stale references when binding a nested result.
-/
namespace SoraSwap.CodeC10N3xSites
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodeC10N3xEntry (arrived stage)
open CodeC10N3xABI (Op prologue simple)
open CodeC10N3xCells (atBase)
open CodeC10N3xDynamic (sh)
open CodeC10N3xAmounts (inputsReady writesBegin)
open CodeC10N3xCompute (step calls)
open CodeC10N3xPath (Node Edge Walk)
open CodeC10N3xSpill (fresh)
open CodeQuoteCalls (Order)
open CodeQuoteIR (State)
open CodeQuoteEval (Inputs Table Call)
open CodeQuoteMachine (Step)

def other : CodeQuoteIR.Word → Bool
  | .asset .. | .unpack .. | .optional .. => true
  | _ => false

def base (o : Order) (s : State) (x k : Nat) :=
  decide (x = 31 ∧ s.reg 31 = .frame (atBase o) ∧ k % 8 = 0 ∧ k+8 ≤ (sh o).bytes)

def memory (o : Order) (s : State) : Option Op → Bool
  | some (.store _ x k) => base o s x k
  | some (.load _ x k) => base o s x k || other (s.reg x)
  | _ => true

def noUse (site count : Nat) (w : CodeQuoteIR.Word) :=
  match w.expr with
  | some term => fresh site count term
  | none => true

def table (s : State) (site count : Nat) :=
  (s.regs ++ s.stack).all fun a => noUse site count a.2

def inspect (f : File) (o : Order) (i : Nat) (s : State) : Step → Bool
  | .invoke _ count _ _ => (calls.lookup i).any fun site => table s site count
  | _ => memory o s (simple f i)

def scan (f : File) (o : Order) : Nat → Nat → State → Bool
  | 0,_,_ => false
  | fuel+1,i,s =>
    match step f (sh o) i s with
    | none => false
    | some op => inspect f o i s op && match op with
      | .next j t => scan f o fuel j t
      | .fork _ j k t => scan f o fuel j t && scan f o fuel k t
      | .invoke _ _ _ t => scan f o fuel (i+1) t
      | .stop _ => true

def audit (f : File) (o : Order) :=
  scan f o 500 (inputsReady o) (stage o (prologue o).length)

def check (f : File) := audit f .burn && audit f .mint

def review (x : Loaded) := x.file.owner != CodeRecipes.hub || check x.file

structure Certified (x : Loaded) : Prop extends abiProof : CodeC10N3xABI.Certified x where
  checked : ∀ o, audit x.file o = true

def Covered (files : List Loaded) :=
  ∃ x ∈ files, x.file.owner = CodeRecipes.hub ∧ Certified x

theorem covered {files : List Loaded} (prior : CodeC10N3xABI.Covered files)
    (ok : files.all review = true) : Covered files := by
  obtain ⟨x,mem,owner,old⟩ := prior
  have scans : audit x.file .burn = true ∧ audit x.file .mint = true := by
    simpa [review,owner,check] using List.all_eq_true.mp ok x mem
  refine ⟨x,mem,owner,old,?_⟩
  intro o
  cases o
  · exact scans.1
  · exact scans.2

end SoraSwap.CodeC10N3xSites
