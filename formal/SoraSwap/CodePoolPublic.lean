/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolEval

/-!
The public quote checks a signed direction and projects the second
word of swap_plan. Each public writer forwards both caller identities
and its exact full-spend bit to the common settlement function.
-/
namespace SoraSwap.CodePoolPublic
open CodePoolTable (Verified program writer)
open CodePoolEval (execute test publicCall outer planner result checked view settle Receipt Planner)
open CodeQuoteEval (eval equal_test lt_test put Inputs)
open CodeImage (File)

variable {f : File} {e : Inputs} {p : Planner}

def reply (r : Nat × Nat × Nat) : Receipt := ⟨[r.2.1],[]⟩

theorem projected (ok : Verified f) (e : Inputs) (p : Planner) (q m : Nat) (full base : Bool) :
    view f e p q (if base then 1 else 0) m full = (p q m full base).map reply := by
  cases base <;> cases full <;>
    simp [view,checked ok,program,CodePoolTable.request,CodePoolTable.query,
      execute,test,eval,equal_test,outer,planner]
  all_goals
    generalize p q m _ _ = r
    cases r <;> simp [result,guard,put,reply,CodePoolEval.prepend]

theorem invalid (ok : Verified f) (e : Inputs) (p : Planner) (q m : Nat) (d : Int) (full : Bool)
    (bad : d ≠ 0 ∧ d ≠ 1) : view f e p q d m full = none := by
  simp [view,checked ok,program,CodePoolTable.request,execute,test,bad.1,bad.2]

theorem account (ok : Verified f) (e : Inputs) (p : Planner) :
    publicCall f e p .execution [] none = some ⟨[e.field 1],[]⟩ := by
  rw [checked ok]
  rfl

def selected (e : Inputs) (asset : Nat) :=
  if e.field 58 = asset then some true else if e.field 60 = asset then some false else none

def one (r : Receipt) : Option Receipt := if r.values.length = 1 then some r else none

theorem returns (e : Inputs) (call : CodePoolEval.Call) (pc index full side : Nat)
    (args : List Nat) :
    execute e call args none (writer pc index full side) e.scratch =
      (call pc 6758 [e.field 0,e.field 0,args[index]?.getD 0,args[index+1]?.getD 0,full,side]).bind one := by
  simp only [writer,execute,List.map_cons,List.map_nil,eval]
  generalize call pc 6758 _ = r
  cases r with
  | none => rfl
  | some r =>
    rcases r with ⟨_|⟨v,_|⟨w,ws⟩⟩,acts⟩ <;>
      simp [one,guard,put,CodePoolEval.prepend]

def request (e : Inputs) (q m : Nat) (full base : Bool) :=
  [e.field 0,e.field 0,q,m,if full then 1 else 0,if base then 1 else 0]

theorem fixed (ok : Verified f) (e : Inputs) (p : Planner) (q m : Nat) (base : Bool) :
    publicCall f e p (if base then .base else .quoteSide) [q,m] none =
      (settle f e p (request e q m true base)).bind one := by
  rw [checked ok]
  cases base <;> simp [program,returns,outer,request]

theorem general (ok : Verified f) (e : Inputs) (p : Planner) (asset q m : Nat) :
    publicCall f e p .selected [asset,q,m] none =
      (selected e asset).bind fun b => (settle f e p (request e q m false b)).bind one := by
  rw [checked ok]
  by_cases base : e.field 58 = asset
  · simp [program,CodePoolTable.selected,execute,test,eval,equal_test,base,selected]
    simp [returns,outer,request]
  · by_cases quoteAsset : e.field 60 = asset <;>
      simp [program,CodePoolTable.selected,execute,test,eval,equal_test,base,quoteAsset,selected]
    simp [returns,outer,request]

end SoraSwap.CodePoolPublic
