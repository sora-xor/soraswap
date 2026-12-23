/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteTable

/-!
Recover quote_bin and assert_valid_fee from the image. Resolve only
the two equality tests of the signed direction argument on each of its
three possible classes. All other tests retain both continuations.
The price loop has a separate checker. At its entry check both live
operands, then forget its scratch and use only its declared result.
-/
namespace SoraSwap.CodeBinMachine
open CodeImage (File text)
open CodeFlow (fetch instruction)
open CodeQuoteIR (Expr Shape Word State get top within saved initial)
open CodeQuoteMachine (allocated ordinary branch)
open CodeRouteMachine (value)

inductive Side where
  | base | quoteSide | invalid
  deriving DecidableEq, Repr

def classify (d : Int) : Side :=
  if d = 0 then .quoteSide else if d = 1 then .base else .invalid

def test (side : Side) : Nat → Option Bool
  | 6 => some (decide (side = .quoteSide))
  | 9 => some (decide (side = .base))
  | _ => none

theorem tests (d : Int) :
    test (classify d) 6 = some (decide (d = 0)) ∧
    test (classify d) 9 = some (decide (d = 1)) := by
  unfold classify
  split
  · subst d; decide
  · split
    · subst d; decide
    · simp_all [test]

def entry : Shape := ⟨688,240,10,1⟩
def fee : Shape := ⟨77,48,1,1⟩

inductive Program where
  | abort (code : Nat)
  | done (amount : Expr)
  | branch (condition : Expr) (yes no : Program)
  | invoke (pc target : Nat) (arg : Expr) (next : Program)
  | price (next : Program)
  deriving DecidableEq, Repr

def quantity : Word → Option Expr
  | .literal 29 => some (.num 0)
  | w => value w

def scale : Word → Option Expr
  | .literal 8 => some (.num 28)
  | w => value w

def unit := 10^28

def clear (s : State) (start : Nat) :=
  (List.range (15-start)).all fun j => decide (s.reg (start+j) = .immediate 0)

def service (f : Shape) (side : Side) (s : State) (op : Nat) : Option State := do
  let a := s.reg 10
  let b := s.reg 11
  match op with
  | 0x1010a =>
    guard (decide (f = entry ∧ a = .value (.arg 6)))
    let .literal n := b | none
    return s.host (.immediate (if ← test side n then 1 else 0))
  | 0x1010f =>
    guard (decide (f = fee ∧ b = .literal 6))
    return s.host (.value (.intLe (.num 0) (← value a)))
  | 0x1010c =>
    guard (decide (f = fee ∧ b = .literal 7))
    return s.host (.value (.lt (← value a) (.num 1000000)))
  | 0x10123 =>
    let .decimalInt rate := b | none
    guard (decide (a = .literal 40) && clear s 12)
    return (s.set 11 .unknown).set 10 (.difference (.num 1000000) rate)
  | 0x10125 =>
    let .difference x y := a | none
    guard (decide (b = .literal 40) && clear s 12)
    return s.host (.value (.rounded (.sub x y) (.num unit) (.num 1000000) (.num 28)))
  | 0x10144 =>
    guard (clear s 12)
    return s.host (.value (.sub (← quantity a) (← quantity b)))
  | 0x1014d => return s.host (.value (.le (← quantity a) (← quantity b)))
  | 0x1014c => return s.host (.value (.lt (← quantity a) (← quantity b)))
  | 0x10147 =>
    guard (decide (s.reg 13 = .immediate 2 ∧ s.reg 14 = .immediate 0))
    let k ← scale (s.reg 12)
    if b = .literal 36 then return s.host (.value (.floor (← quantity a) k))
    return s.host (.value (.rounded (← quantity a) (.num unit) (← value b) k))
  | 0x10150 =>
    guard (decide (s.reg 12 = .literal 36 ∧ s.reg 14 = .immediate 2 ∧ s.reg 15 = .immediate 0))
    return s.host (.value (.rounded (← quantity a) (← value b) (.num unit) (← scale (s.reg 13))))
  | 0x50 | 0x10036 | 0x1014a | 0x1014e =>
    CodeRouteMachine.service s op
  | _ => none

def invoke (s : State) (pc dst : Nat) : Option (Expr × State) := do
  guard (dst == 116 || dst == fee.root)
  let .frame start := s.reg 10 | none
  let .frame out := s.reg 12 | none
  guard (decide (s.reg 31 = .frame (top-entry.bytes) ∧ s.reg 11 = .immediate 1 ∧
    s.reg 13 = .immediate 1))
  guard (within entry start 1 && within entry out 1)
  return (← value (get s.stack start),s.spill pc out 1)

def resume (s : State) : Option State := do
  let frame := top - entry.bytes
  guard (decide (s.reg 31 = .frame frame ∧ s.reg 6 = .value (.arg 5) ∧
    get s.stack (frame+56) = .value (.arg 4)))
  return ⟨[(31,.frame frame),(24,.value (.result 815 0))],
    (frame+112,.unknown)::(frame+120,.unknown)::s.stack,s.out⟩

def finish (s : State) (f : Shape) : Option Program := do
  guard (decide (s.reg 31 = .frame top ∧ s.reg 10 = .output ∧ s.reg 11 = .immediate 1))
  guard (saved.all fun r => decide (s.reg r = .saved r))
  let w := get s.out 0
  if f = fee then
    guard (decide (w = .immediate 0))
    return .done (.num 0)
  return .done (← quantity w)

/-- Both publications are followed by four zeroing moves and a host call.
    The error path preserves the code in r11. The decimal conversion
    clears r11 along with the mode and status inputs. Neither final host
    call is accepted as a standalone instruction. -/
def published (t : CodeFlow.Text) (pc : Nat) (abort : Bool) :=
  let zeros := (List.range 4).map (fun i => 0x20000000 + ((i + if abort then 12 else 11) <<< 16))
  let words := zeros ++ [if abort then 0x60000004 else 0x62010120]
  pc + words.length < t.size && (List.range words.length).map (fun j => fetch t (pc+1+j)) == words

def trace (file : File) (f : Shape) (side : Side) : Nat → Nat → State → Option Program
  | 0,_,_ => none
  | fuel+1,i,s => do
    let t := text file
    guard (i < t.size)
    if i = 815 then
      guard (decide (f = entry))
      return .price (← trace file f side fuel 1017 (← resume s))
    match instruction t i with
    | .bad | .halt => none
    | .jump j => trace file f side fuel j s
    | .next => trace file f side fuel (i+1) (← ordinary file f s (fetch t i))
    | .branch dst =>
      match ← branch (fetch t i) i dst s with
      | .next j u => trace file f side fuel j u
      | .fork e j k u =>
        return .branch e (← trace file f side fuel j u) (← trace file f side fuel k u)
      | _ => none
    | .call dst =>
      guard (decide (f = entry))
      let (arg,u) ← invoke s i dst
      return .invoke i dst arg (← trace file f side fuel (i+1) u)
    | .ret => finish s f
    | .host 0xe0 =>
      if i = 37 then
        let .immediate code := s.reg 11 | none
        guard (decide (s.reg 10 = .literal 2) && published t i true)
        return .abort code
      guard (i == 1030 && published t i false)
      let rate ← value (s.reg 10)
      trace file f side fuel (i+6) (s.host (.decimalInt rate))
    | .host op => trace file f side fuel (i+1) (← service f side s op)

def extract (file : File) (f : Shape) (side : Side) : Option Program := do
  guard (allocated file f)
  trace file f side 400 f.root initial

end SoraSwap.CodeBinMachine
