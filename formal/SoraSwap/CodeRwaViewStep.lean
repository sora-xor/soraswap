/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaViews
import SoraSwap.CodeRwaStep

/-!
Run the same instruction decoder with the view's input and output
frame. The host supplies independent presence bits for each field.
Only stores to the declared tuple slots extend the writer memory model.
-/
namespace SoraSwap.CodeRwaViewStep
open CodeRwaViews (Program View load)
open CodeRwaMachine (State Cell Event saved target step)

inductive Case where
  | main | subject
  | market (registered price shares status : Bool)
  | window (configured : Bool)
  | state (registered shares payout status : Bool)
  | terms (price payout deadline : Bool)
  deriving DecidableEq, Repr

def Case.view : Case → View
  | .main => .main
  | .subject => .subject
  | .market .. => .market
  | .window .. => .window
  | .state .. => .state
  | .terms .. => .terms

def arguments : View → List Cell
  | .main | .subject => []
  | .market | .window => [.market]
  | .state | .terms => [.rid]

def present : Case → Nat → Option Bool
  | .market r _ _ _,2 | .state r _ _ _,13 => some r
  | .market _ p _ _,26 | .terms p _ _,33 => some p
  | .market _ _ q _,28 | .state _ q _ _,16 => some q
  | .market _ _ _ h,29 | .state _ _ _ h,10 => some h
  | .state _ _ y _,31 | .terms _ y _,31 => some y
  | .terms _ _ d,34 => some d
  | .window w,46 => some w
  | _,_ => none

def initial (v : View) : State :=
  ⟨v.entry,fun i => match i with
    | 10 => .ptr 640
    | 11 => .raw (arguments v).length
    | 12 => .ptr 704
    | 13 => .raw v.width
    | 31 => .ptr 512
    | _ => if i ∈ saved then .saved i else .missing,
    fun i => if i = 640 then (arguments v).headD .missing else .missing,768,[]⟩

def advance (p : Case) (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  if w = 0x60000050 then
    let key := s.reg 10
    let i ← target key
    let hit ← present p i
    return (t.record (.lookup key)).reply (if hit then .blob i else .raw 0)
  if w = 0x350b0020 then return t.put 11 (.raw 4)
  if w = 0x350b0023 then return t.put 11 (.raw 3)
  if w >>> 24 = 0x31 then
    let .ptr base := s.reg ((w >>> 16) % 256) | none
    if base = 704 then
      let i := w % 256
      let v := s.reg ((w >>> 8) % 256)
      guard (i % 8 = 0 ∧ i < 8*p.view.width ∧ v ≠ .missing)
      return {t with mem := fun j => if j = base+i then v else s.mem j}
  guard (w >>> 24 ≠ 0x60 ∨ w = 0x60000056 ∨ w = 0x600000f0)
  guard (w >>> 24 ≠ 0x62 ∨ w = 0x62010035 ∨ w = 0x62010036 ∨ w = 0x62010027)
  step (.issue .ok) s w

structure Receipt where
  log : List Event
  values : List Cell
  deriving Repr, DecidableEq

def run (b : Program) (p : Case) : Nat → State → Option Receipt
  | 0,_ => none
  | fuel+1,s => do
    let w ← b.fetch s.pc
    if w = 0x48000100 ∧ s.reg 1 = .saved 1 then
      guard (s.reg 31 = .ptr 512 ∧ s.reg 10 = .ptr 704 ∧ s.reg 11 = .raw p.view.width)
      guard (saved.all (fun i => s.reg i == .saved i))
      let outputs := (List.range p.view.width).map (fun i => s.mem (704+8*i))
      guard (outputs.all (· != .missing))
      return ⟨s.events.reverse,outputs⟩
    run b p fuel (← advance p s w)

def execute (b : Program) (p : Case) := run b p 192 (initial p.view)
def interpret (f : CodeImage.File) (p : Case) := execute (load f) p

end SoraSwap.CodeRwaViewStep
