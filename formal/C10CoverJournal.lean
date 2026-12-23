/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverReceipt
import C10CoverObservation

/-! Factor the remaining native journal gate out of the concrete replay.
No external registry, host state or authenticated capture is assumed to pass. -/
namespace CoverPayment
open SoraSwap
open GuestCover (seed guest payment observation)
open GuestChildren (env)
open IdentifierSamples (profile)
open NativeC10ChildReceipt (Transcript Pair)
open CodeC10ChildTree (Output)
open CodeC10GuestCalls (Invocation)
open CodeC10ArgumentSelection (start)
open CodeC10HostQueue (Input)
open NativeC10JournalReceipt (check)

set_option maxRecDepth 6000
set_option Elab.async false
set_option maxHeartbeats 1400000

private def replay (src : Option Invocation) (calls : List CodeC10ChildJournal.Observation)
    (gate : Invocation → Output → Bool) : Option Pair := do
  let j ← src
  let out ← CodeC10ChildTree.run env 1 j []
  guard (CodeC10ChildJournal.compare out.principals calls)
  guard (gate j out)
  return (j,out)

private theorem tested {src : Option Invocation} {j : Invocation} {out : Output}
    {calls : List CodeC10ChildJournal.Observation} (gate : Invocation → Output → Bool)
    (first : src = some j) (run : CodeC10ChildTree.run env 1 j [] = some out)
    (observed : CodeC10ChildJournal.compare out.principals calls = true) :
    replay src calls gate = if gate j out then some (j,out) else none := by
  cases yes : gate j out <;>
    simp only [replay,first,bind,Option.bind_some,run,observed,yes,guard,pure,
      Bool.false_eq_true,↓reduceIte] <;> rfl

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}
    {names : CodePublicFrame.Names 2} {lit : CodeC10Exposure.Literals} {tr : NativeC10Privacy.View 2}

theorem nativeJournal (m : WriterAmounts.Model 2) (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10ChildReceipt.verify profile seed env codes ctx hist states i enc chain layout protect
      limit strict d w query fees q names lit 1 [] (trace s allow m) [host observation] tr =
    if check env.files codes env.table ctx hist states i enc chain layout protect limit strict d w
        query fees q names lit guest output.principals ((trace s allow m).record [host observation])
        [host observation] tr then some pair else none :=
  tested (out := output) (calls := [observation])
    (fun j out => check env.files codes env.table ctx hist states i enc chain layout protect limit
       strict d w query fees q names lit j out.principals ((trace s allow m).record [host observation])
       [host observation] tr) (launched ok) tree GuestCover.compared

theorem nativePriced (m : WriterAmounts.Model 2) (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10PriceReceipt.verify profile env 1 [] [] [] [reading] chain (trace s allow m)
        [host observation]
        (NativeC10ChildReceipt.verify profile seed env codes ctx hist states i enc chain layout
          protect limit strict d w query fees q names lit 1 [] (trace s allow m) [host observation] tr)
      = some ((pair,[]),[charge]) ↔
    check env.files codes env.table ctx hist states i enc chain layout protect limit strict d w
        query fees q names lit guest output.principals ((trace s allow m).record [host observation])
        [host observation] tr = true := by
  rw [nativeJournal m ok]
  split
  · exact iff_of_true (priced GuestCover.kind m ok) (by assumption)
  · exact iff_of_false (by change (none : Option _) ≠ some ((pair,[]),[charge]); exact nofun)
      (by assumption)

theorem nativeRejected (m : WriterAmounts.Model 2) (bad : Ledger.run allow s [payment.op] = none) :
    NativeC10ChildReceipt.verify profile seed env codes ctx hist states i enc chain layout protect
      limit strict d w query fees q names lit 1 [] (trace s allow m) [host observation] tr = none := by
  have failed : ∀ (calls : List CodeC10ChildJournal.Observation) (gate : Invocation → Output → Bool),
      replay (start profile chain directory seed s (steps allow)) calls gate = none := by
    intro calls gate
    rw [replay,(declined bad).1]; rfl
  exact failed [observation] (fun j out =>
    check env.files codes env.table ctx hist states i enc chain layout protect limit strict d w
      query fees q names lit j out.principals ((trace s allow m).record [host observation])
      [host observation] tr)

end CoverPayment
