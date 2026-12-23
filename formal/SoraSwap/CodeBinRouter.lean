/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinPrivacy
import SoraSwap.CodeRouteLedger

/-!
An independent implementation of the child answer for the router model.
Respond to the three decoded pool requests by replaying the quote view on
one snapshot. The actual router calls the pool once. This construction
does not identify the pool bytecode with the replayer.
-/
namespace SoraSwap.CodeBinRouter
open CodeBinEval (Host)
open CodeBinBundle (Checked)
open CodeBinReplay (Matching run)
open CodeBinPrivacy (visible)
open CodeImage (File)
open CodeQuoteEval (Inputs)
open CodeRouteEval (Answer)
open CodeRouteLedger (prepare plan commit)
open CodeRoutePool (Child Snapshot Ready)
open CodeRoutePrograms (side code)
open CodeRouteRecord (Store)
open CodeRouteTable (Method)
open SwapIntent (Venue)

variable {n : Nat} {f g : File} {e other : Host} {v : Venue n} {step : Int}
  {u : Inputs} {i : Fin n} {address height depth amount minimum : Nat}
  {m : Method} {x : Int} {s : Store}

def dispatch (base : Bool) (address : Nat) (pay : Nat → Nat → Option Nat) : Answer :=
  fun pc desc receiver params =>
    if receiver = address then
      match pc,desc,params with
      | 1252,46,[amount,b,minimum,1] => if b = code base then pay amount minimum else none
      | 1597,50,[amount,minimum] => if base then pay amount minimum else none
      | 1704,52,[amount,minimum] => if base then none else pay amount minimum
      | _,_,_ => none
    else none

def answer (f : File) (e : Host) (v : Venue n) (step : Int) (address : Nat) : Answer :=
  dispatch v.base address fun q limit => (run f e v.pool step q limit true).map Prod.snd

theorem child (image : Checked f) (ok : Matching e v.pool step) :
    Child v address (answer f e v step address) := by
  intro direct q limit
  cases direct <;> cases b : v.base <;>
    simp [answer,dispatch,CodeRoutePrograms.pc,CodeRoutePrograms.descriptor,
      CodeRoutePrograms.request,CodeSwap.swap,CodeSwap.debit,b,CodeBinReplay.permitted image ok]

theorem exact (image : Checked f) (ok : Matching e v.pool step)
    (history : CodeRouteRecord.Checked f) (snap : Snapshot v u i address) (ready : Ready v u)
    (direction : side m x = code v.base) :
    prepare f v u (answer f e v step address) s height depth m amount x minimum =
      (run f e v.pool step amount minimum true).map fun r =>
        if m = .direct then ⟨r.2,[],[]⟩ else plan v i s height amount minimum r.2 := by
  rw [CodeBinReplay.permitted image ok]
  by_cases direct : m = .direct
  · subst m
    simpa only [ite_true] using CodeRouteLedger.quoted image.route snap ready
      (child image ok) direction (s := s) (height := height) (depth := depth)
      (q := amount) (limit := minimum)
  · simp only [ite_eq_right direct]
    exact CodeRouteLedger.prepared image.route history snap ready (child image ok) direction direct

theorem rejected (image : Checked f) (ok : Matching e v.pool step)
    (history : CodeRouteRecord.Checked f) (snap : Snapshot v u i address) (ready : Ready v u)
    (direction : side m x = code v.base)
    (failed : run f e v.pool step amount minimum true = none)
    (auth : Ledger.Admit n) (l : Ledger.State n) :
    commit auth l s (prepare f v u (answer f e v step address) s height depth m amount x minimum) =
      (l,s) := by
  rw [CodeBinRouter.exact image ok history snap ready direction,failed]
  rfl

/-- Even a rejected child request reveals no difference in these state changes.
    The admitting host, caller, router inputs and initial books are fixed. -/
theorem privateCommit (image : Checked f) (right : Checked g) (same : visible e = visible other)
    (auth : Ledger.Admit n) (l : Ledger.State n) :
    commit auth l s (prepare f v u (answer f e v step address) s height depth m amount x minimum) =
    commit auth l s (prepare f v u (answer g other v step address) s height depth m amount x minimum) := by
  simp only [answer,CodeBinPrivacy.identical image right same]

end SoraSwap.CodeBinRouter
