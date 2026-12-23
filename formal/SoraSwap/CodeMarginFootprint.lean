/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginPlan

/-! Method-specific access to storage, asset definitions and public host
arguments. No abort sends a packet. Self-funding a new row and
an unsafe withdrawal stage writes that the host must discard. -/
namespace SoraSwap.CodeMarginFootprint
open CodeMarginBlocks (Action)
open CodeMarginMachine (Cell Event Path Result interpret)
open CodeMarginSpec (key value m linked owed spec paths exhaustive)
open CodeMarginDecode (expected changes writes packets)
open CodePolicy (Loaded)

def account (ns : List Nat) := ns.map (fun i => key i)
def market (ns : List Nat) := ns.map (fun i => key i .market)
def stored (ns : List Nat) := ns.map (fun i => key i (value 15))

def reads : Action → List Cell
  | .register | .configure => market [20]
  | .deposit => market [20,23,33] ++ account [1,15,3,5] ++ stored [39]
  | .withdraw => account [1,15,3,5,6] ++ stored [39,32,23,33]
  | .approve => account [1,15,5]
  | .lock => market [20] ++ account [1,15,3,5,18] ++ stored [39]
  | .release => market [20] ++ account [1,15,3,5] ++ stored [39]
  | .liquidate => account [1,15,6,3,5,8] ++ stored [32,33,37,23,20]
  | .market => market [20,39,32]
  | .health => account [1,3,5,6,8]
  | .approval => account [18]
  | .penalty => market [37]
  | .main => []

def discarded : Path → List (Cell × Cell)
  | .deposit (.self true) => CodeMarginDecode.fresh
  | .withdraw (.checked c false) => changes (.withdraw c)
  | _ => []

def edits (p : Path) := ((expected p).map (fun raw => changes raw.edit)).getD (discarded p)

def published : Action → List Cell
  | .register => [.lit 17]
  | .configure => [m 20,.authority,.lit 17]
  | .approve => [value 1,.authority,value 15,.market,.lit 17]
  | .deposit => [value 1,.authority,value 15,.market,m 23,m 33,.qty,.raw 0,value 5,value 3,.lit 17]
  | .withdraw => [value 1,.authority,value 5,value 3,linked 23,linked 33,.qty,.raw 0,.lit 17]
  | .lock | .release => [m 20,.authority,value 15,.market,value 5,value 3,.lit 17]
  | .liquidate => [linked 33,linked 23,linked 20,value 3,owed true true,owed true false,
      owed false true,owed false false,.raw 0,.lit 17]
  | _ => []

def registry : Action → List Cell
  | .liquidate => [linked 33]
  | _ => []

def allowed (p : Path) : Event → Bool
  | .lookup k => (reads p.action).contains k
  | .write k v => (edits p).contains (k,v)
  | .publish v => (published p.action).contains v
  | .definition a | .explicit a => (registry p.action).contains a
  | .payment pc op args => pc == 2182 && op == 44 && args.all (published p.action).contains
  | .test .. => true

def check (p : Path) : Bool :=
  (spec p).log.all (allowed p) && writes (spec p).log == edits p &&
    match (spec p).final with
    | .returned _ => (packets (spec p).log).length ≤ 1
    | .aborted _ _ => decide (writes (spec p).log =
        discarded p ∧ packets (spec p).log = [])

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem inspected : paths.all check = true := by decide +kernel

variable {p : Path} {r : Result}

theorem bounded (seen : r = spec p) :
    (∀ e ∈ r.log, allowed p e = true) ∧ writes r.log = edits p ∧
    (∀ i j, r.final = .aborted i j → writes r.log =
      discarded p ∧ packets r.log = []) ∧
    (packets r.log).length ≤ 1 := by
  have cert := List.all_eq_true.mp inspected p (exhaustive p)
  unfold check at cert
  subst r
  obtain ⟨h,other⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨log,saved⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨List.all_eq_true.mp log,eq_of_beq saved,?_⟩
  cases e : (spec p).final <;> simp [e] at other ⊢
  all_goals grind

end SoraSwap.CodeMarginFootprint
