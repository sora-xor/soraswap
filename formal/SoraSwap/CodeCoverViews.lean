/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverSpec

/-!
All twelve public view roots use the same instruction interpreter as
the payment frames. We model initialized globals and complete or absent
policy rows. The existence check and balance helper are themselves
interpreted. An aborted helper suppresses the caller's continuation.
-/
namespace SoraSwap.CodeCoverViews
open CodeCoverMachine CodeCoverBlocks
open CodeCoverSpec (global atKey get row addI subQ)
open CodePolicy (Loaded)

inductive Branch where
  | main | automation | count | config | nextId | terms | lifecycle
  | reserve (surplus : Bool)
  | state (found : Bool)
  | observation (found : Bool)
  | schedule (found : Bool)
  | window (zero : Option Bool)
  deriving DecidableEq, Repr

def Branch.action : Branch → Action
  | .main => .main
  | .automation => .automation
  | .count => .count
  | .config => .config
  | .nextId => .nextId
  | .terms => .terms
  | .lifecycle => .lifecycle
  | .reserve _ => .reserve
  | .state _ => .state
  | .observation _ => .observation
  | .schedule _ => .schedule
  | .window _ => .window

def Branch.found : Branch → Bool
  | .state present | .observation present | .schedule present => present
  | .window zero => zero.isSome
  | _ => false

def Branch.host (b : Branch) : Host
  | .lookup (.key _ (.encoded 4 .id)) => some b.found
  | .lookup (.lit _) => some true
  | .test 6637 0x1014e (.out 6627) (.field (.lit 16)) =>
    match b with
    | .reserve yes => some yes
    | _ => none
  | .test 2855 0x1010a (.field (.key 72 (.encoded 4 .id))) (.lit 21) =>
    match b with
    | .window z => z
    | _ => none
  | .test 2855 0x1010a (.lit 21) (.lit 21) => some true
  | _ => none

/-- The only helper result used by a view is the balance. Replace
the symbolic result slot in the comparison and returned expressions. -/
def substitute (pc : Nat) (v : Cell) : Cell → Cell
  | .out site => if pc = site then v else .out site
  | .binary op a b => .binary op (substitute pc v a) (substitute pc v b)
  | other => other

def resume (pc : Nat) (v : Cell) : Event → Event
  | .test i op a b => .test i op (substitute pc v a) (substitute pc v b)
  | e => e

def link (program : Program) (b : Branch) (r : Result) : Option Result := do
  let e@(.call pc callee args) :: tail := r.log | return r
  let child ← match callee,args with
    | .balance,[] => invoke program .balance (answer .balance)
    | .existsCheck,[.id] => invoke program .existsCheck (answer (.existsCheck b.found))
    | _,_ => none
  match child.final with
  | .aborted t code => return ⟨.aborted t code,e :: child.log⟩
  | .returned [v] =>
    let .returned out := r.final | none
    return ⟨.returned (out.map (substitute pc v)),e :: (child.log ++ tail.map (resume pc v))⟩
  | _ => none

def run (program : Program) (b : Branch) :=
  (invoke program (.root b.action) b.host).bind (link program b)

def globals (keys : List Nat) : Result := ⟨.returned (keys.map global),keys.map get⟩

def guarded (pc : Nat) (found : Bool) (tail : List Event) (out : List Cell) : Result :=
  let xs : List Event := [.call pc .existsCheck [.id],row 5]
  if found then ⟨.returned out,xs ++ tail⟩
  else ⟨.aborted 2 19,xs ++ [.publish (.lit 2)]⟩

def stateKeys := [90,91,14,85,92,93,94,22,95,76,70]
def observed := [78,77,80,81]
def schedule := [74,75,85,86,17]
def cash := Cell.cash (global 27) (global 46)

def spec : Branch → Result
  | .main => globals [6]
  | .automation => globals [6,7,8,9,10,11,12]
  | .count => globals [18]
  | .config => globals [46,27,25,12,51,7,8,9,28]
  | .nextId => globals [58]
  | .terms => globals [37,30,31,32,33,34,35,36]
  | .lifecycle => globals [43,41,42,44,55,56,57]
  | .reserve yes =>
    let more := if yes then [get 16] else []
    let surplus := if yes then subQ cash (global 16) else Cell.lit 23
    ⟨.returned [cash,global 16,surplus,global 52,global 53],
      [.call 6627 .balance [],get 27,get 46,.publish (global 27),.publish (global 46),
        .cash (global 27) (global 46),get 16,.test 6637 0x1014e cash (global 16)] ++
        more ++ [get 16,get 52,get 53]⟩
  | .state found =>
    let out := if found then Cell.lit 19 :: stateKeys.map atKey
      else [21,83,83,23,21,21,23,23,21,21,21,23].map Cell.lit
    ⟨.returned out,row 5 :: stateKeys.map row⟩
  | .observation found => guarded 3209 found (observed.map row) (observed.map atKey)
  | .schedule found => guarded 3407 found (schedule.map row) (schedule.map atKey)
  | .window zero =>
    let out := if zero.getD true then [Cell.lit 21,.lit 21] else [atKey 72,addI (atKey 72) (.lit 73)]
    guarded 2821 zero.isSome [row 72,.test 2855 0x1010a (atKey 72) (.lit 21)] out

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem replay (b : Branch) : run known b = some (spec b) := by
  cases b <;> repeat' first | decide +kernel | (rename_i x; cases x)

variable {x : Loaded}

theorem actual (ok : CodeCoverImage.Checked x) (b : Branch) :
    run (load x.file) b = some (spec b) := by rw [ok.code,replay]

/-- Calls are kept in the host transcript with the precise argument
vector. Only the two interpreted helpers may occur. -/
def unsafeEffect : Event → Bool
  | .call 6627 .balance [] => false
  | .call 2821 .existsCheck [.id] | .call 3209 .existsCheck [.id]
  | .call 3407 .existsCheck [.id] => false
  | .call .. | .payment .. | .write .. | .definition _ | .explicit _ => true
  | _ => false

def published : Event → Option Cell
  | .publish v => some v
  | _ => none

def exposed : Branch → List Cell
  | .reserve _ => [global 27,global 46]
  | .window none | .observation false | .schedule false => [.lit 2]
  | _ => []

def asksPolicy : Branch → Bool
  | .window _ | .observation _ | .schedule _ | .state _ => true
  | _ => false

def policyOwnerRead (e : Event) := e == row 5

theorem inert (ok : CodeCoverImage.Checked x) (b : Branch) :
    ∃ r, run (load x.file) b = some r ∧ r.log.filter unsafeEffect = [] ∧
      r.log.filterMap published = exposed b ∧
      r.log.filter policyOwnerRead = (if asksPolicy b then [row 5] else []) ∧
      r.log.filter (fun e => e == get 0 || e == get 26) = [] := by
  refine ⟨_,actual ok b,?_⟩
  cases b <;> repeat' first | decide +kernel | (rename_i y; cases y)

/-- Public roots are exactly these twelve methods, including every
public root usable without a policy identifier. -/
theorem public_iff {files : List Loaded} {bundle : List AssetAccess.Entry}
    (ok : CodeCoverImage.Bundle files bundle) (a : Action) :
    ((bundle.filter fun e => e.name == owner ++ "." ++ a.name).map
      fun e => (e.mutable,e.role)) = [(false,.anyone)] ↔ ∃ b : Branch, b.action = a := by
  have role := ok.roles a
  unfold CodeCoverImage.access at role
  rw [role]
  constructor
  · intro valid
    cases a <;> simp [Action.mask] at valid
    · exact ⟨.automation,rfl⟩
    · exact ⟨.count,rfl⟩
    · exact ⟨.main,rfl⟩
    · exact ⟨.config,rfl⟩
    · exact ⟨.nextId,rfl⟩
    · exact ⟨.window none,rfl⟩
    · exact ⟨.observation false,rfl⟩
    · exact ⟨.schedule false,rfl⟩
    · exact ⟨.state false,rfl⟩
    · exact ⟨.terms,rfl⟩
    · exact ⟨.reserve false,rfl⟩
    · exact ⟨.lifecycle,rfl⟩
  · rintro ⟨b,rfl⟩
    cases b <;> rfl

end SoraSwap.CodeCoverViews
