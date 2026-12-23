/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolABI

/-!
The pool's swap_output_from_gross and swap_net_for_available are
inlined. Symbolically read both price directions in the swap_plan frame.
A result reference is indexed by the producing instruction PC, including
private calls. The larger fragment ends immediately before the test that
the fill is nonzero. It returns the gross and output from slots 168/176.
-/
namespace SoraSwap.CodePoolInverse
open CodeImage (File text)
open CodePoolABI (plan)
open CodeQuoteIR (Shape Expr Word State initial top get within saved)
open CodeC10Router (ordinary branch)
open CodePoolABI (allocated)
open CodeFlow (fetch)
open CodeC10Control (instruction)

def adjustment : Shape := ⟨2991,64,2,1⟩
def multiplier : Shape := ⟨3025,32,1,1⟩
def minimum : Shape := ⟨3731,32,2,1⟩

def signatures (f : File) :=
  CodePoolABI.planSignature f &&
  CodeC10Literals.callable f adjustment [[5,2],[5,0]] [[5,2]] &&
  CodeC10Literals.callable f multiplier [[5,0]] [[5,1]] &&
  CodeC10Literals.callable f minimum [[5,2],[5,2]] [[5,2]]

inductive Op where
  | ratio (numerator denominator : Expr)
  | rounded (ceil : Bool) (amount factor divisor scale : Expr)
  | call (dst : Nat) (args : List Expr)
  deriving DecidableEq, Repr

inductive Program where
  | done (out : List Expr)
  | bind (pc : Nat) (op : Op) (next : Program)
  | choose (a b : Expr) (yes no : Program)
  deriving DecidableEq, Repr

def value : Word → Option Expr
  | .value e => some e
  | _ => none

def scale : Word → Option Expr
  | .literal 41 => some (.num 28)
  | w => value w

def clear (s : State) (regs : List Nat) :=
  regs.all fun i => decide (s.reg i = .immediate 0)

def ceiling : Word → Option Bool
  | .immediate 2 => some false
  | .immediate 3 => some true
  | _ => none

def unit := 10 ^ 28

def arithmetic (s : State) (op : Nat) : Option Op := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0x10125 =>
    let .difference lhs rhs := a | none
    guard (decide (b = .literal 42) && clear s [12,13,14])
    return .ratio (.sub lhs rhs) (.num 1000000)
  | 0x10147 =>
    guard (clear s [14])
    return .rounded (← ceiling (s.reg 13)) (← value a) (.num unit)
      (← value b) (← scale (s.reg 12))
  | 0x10150 =>
    guard (decide (s.reg 12 = .literal 43) && clear s [15])
    return .rounded (← ceiling (s.reg 14)) (← value a) (← value b)
      (.num unit) (← scale (s.reg 13))
  | _ => none

/-- Resolve the direction test only against the direction slot. Run
    extraction for both choices. Other comparisons retain both arms.
    Preserve the zero trap-mode registers across decimal subtraction. -/
def service (f : Shape) (base : Bool) (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0x1010a =>
    guard (decide (f = plan ∧ a = .value (.arg 3) ∧ b = .literal 9))
    return s.host (.immediate (if base then 1 else 0))
  | 0x10123 =>
    let .decimalInt rate := b | none
    guard (decide (f = multiplier ∧ a = .literal 42) && clear s [12,13,14])
    return (s.set 11 .unknown).set 10 (.difference (.num 1000000) rate)
  | 0x1014d => return s.host (.value (.le (← value a) (← value b)))
  | 0x1014f => return s.host (.value (.le (← value b) (← value a)))
  | _ => none

def conversion (t : CodeFlow.Text) (pc : Nat) :=
  pc == 3031 && pc + 5 < t.size &&
    (List.range 5).map (fun j => fetch t (pc+1+j)) ==
      [0x20580000,0x20600000,0x20680000,0x20700000,0x60010120]

def invoke (f : Shape) (s : State) (pc dst : Nat) : Option (Op × State) := do
  let callee ← [adjustment,multiplier,minimum].find? fun c => c.root == dst
  let .frame args := s.reg 10 | none
  let .frame out := s.reg 12 | none
  guard (decide (s.reg 31 = .frame (top-f.bytes) ∧ s.reg 11 = .immediate callee.args ∧
    s.reg 13 = .immediate 1))
  guard (within f args callee.args && within f out 1)
  if f = plan then guard (args = top-plan.bytes+336 ∧ out = top-plan.bytes+360)
  let xs ← (List.range callee.args).mapM fun j => value (get s.stack (args+8*j))
  return (.call dst xs, s.spill pc out 1)

def finish (s : State) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate 1))
  guard (saved.all fun i => decide (s.reg i = .saved i))
  return .done [← value (get s.out 0)]

def frame := top - plan.bytes

/-- The inlined section may overwrite its two result slots and its
    scratch argument table. None of the other stack cells can change. -/
def move (file : File) (f : Shape) (s : State) (w : Nat) : Option State := do
  if f = plan then
    if let some (.store _ base offset) := CodeC10Word.decode w then
      let .frame a := s.reg base | none
      guard ([168,176,336,344].any fun k => CodeC10Router.address a offset == frame + k)
  ordinary file f s w

def trace (file : File) (f : Shape) (base : Bool) (exit : Nat) :
    Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,pc,s => do
    let t := text file
    guard (pc < t.size)
    if f = plan ∧ pc = exit then
      guard (decide (s.reg 31 = .frame frame))
      if exit = 7672 then return .done [← value (s.reg 8)]
      return .done [← value (get s.stack (frame+168)),← value (get s.stack (frame+176))]
    let word := fetch t pc
    match instruction t pc with
    | .next => trace file f base exit fuel (pc+1) (← move file f s word)
    | .jump j => trace file f base exit fuel j s
    | .call dst =>
      let (op,u) ← invoke f s pc dst
      return .bind pc op (← trace file f base exit fuel (pc+1) u)
    | .branch dst =>
      match ← branch word pc dst s with
      | .next j u => trace file f base exit fuel j u
      | .fork (.le a b) yes no u =>
        return .choose a b (← trace file f base exit fuel yes u)
          (← trace file f base exit fuel no u)
      | _ => none
    | .host 0xe0 =>
      guard (decide (f = multiplier) && conversion t pc)
      let rate ← value (s.reg 10)
      trace file f base exit fuel (pc+6) (s.host (.decimalInt rate))
    | .host op =>
      if let some action := arithmetic s op then
        let next := s.host (.value (.result pc 0))
        return .bind pc action (← trace file f base exit fuel (pc+1) next)
      trace file f base exit fuel (pc+1) (← service f base s op)
    | .ret => guard (f ≠ plan); finish s
    | _ => none

def helper (file : File) (f : Shape) : Option Program := do
  guard (allocated file f)
  trace file f false 0 50 f.root initial

/-- Arguments of the isolated block are gross limit, payable, price,
    base input flag, fee, input precision, output precision. -/
def context : State :=
  ⟨[(31,.frame frame),(4,.value (.arg 0)),(24,.value (.arg 2))],
   [(frame+160,.value (.arg 1)),(frame+48,.value (.arg 3)),
    (frame+72,.value (.arg 4)),(frame+56,.value (.arg 5)),(frame+64,.value (.arg 6))],[]⟩

def inverse (f : File) (base : Bool) :=
  trace f plan base 7672 20 7660 context

def fragment (f : File) (base : Bool) :=
  trace f plan base 7701 120 7634 context

end SoraSwap.CodePoolInverse
