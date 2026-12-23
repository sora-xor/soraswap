/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveServices

/-!
Execute a private helper from its entry PC, including discontiguous
abort code. The bound is on executed instructions, not static length.
Only a restored return or the explicit abort service finishes a run.
-/
namespace SoraSwap.CodeMoveMachine
open CodeMoveSpec (Kind Flags)
open CodeMoveBlocks (site contents exitCode)

def step (k : Kind) (c : Flags) (s : State) (w : Nat) : Option State := do
  let op := w >>> 24
  let d := (w >>> 16) % 256
  let x := (w >>> 8) % 256
  let y := w % 256
  let imm := w % 65536
  let t := {s with pc := s.pc + 1}
  match op with
  | 0x20 => return t.put d (← add k (s.reg x) y)
  | 0x23 =>
    let .raw b := s.reg x | none
    return t.put d (.raw (b ^^^ y))
  | 0x0e | 0x0f =>
    guard (s.reg y = .raw 0)
    let nz ← nonzero (s.reg x)
    return t.put d (.raw (if op = 0x0e then (!nz).toNat else nz.toNat))
  | 0x30 =>
    let v ← read k s (s.reg x) y
    guard (v ≠ .missing)
    return t.put d v
  | 0x31 => store k t (s.reg d) y (s.reg x)
  | 0x34 => return t.put d (.lit imm)
  | 0x35 =>
    if imm = (site k).count then return t.put d (.raw 1)
    guard (k = .perps ∧ imm = 15)
    return t.put d (.raw k.error)
  | 0x40 | 0x41 =>
    let .raw a := s.reg d | none
    let .raw b := s.reg x | none
    guard (y < 128)
    if (op == 0x40) == (a == b) then return {s with pc := s.pc+y}
    return t
  | 0x46 =>
    guard (d = 0 ∧ (imm < 32768 ∨ 65536 ≤ s.pc+imm))
    return {s with pc := if imm < 32768 then s.pc+imm else s.pc+imm-65536}
  | 0x60 | 0x62 => service k c t w
  | _ => none

def fetch (body stub : List Nat) (k : Kind) (pc : Nat) : Option Nat := do
  if (site k).entry ≤ pc then body[pc-(site k).entry]?
  else
    guard ((site k).handler ≤ pc)
    stub[pc-(site k).handler]?

def run (body stub : List Nat) (k : Kind) (c : Flags) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← fetch body stub k s.pc
    if w = 0x48000100 then
      guard (restored s)
      return ⟨.returned,s.events.reverse⟩
    if w = 0x60000004 then
      let .lit table := s.reg 10 | none
      let .raw id := s.reg 11 | none
      guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
      return ⟨.aborted table id,s.events.reverse⟩
    run body stub k c fuel (← step k c s w)

def execute (body stub : List Nat) (k : Kind) (c : Flags) :=
  run body stub k c 144 (initial k)

def interpret (f : CodeImage.File) (k : Kind) (c : Flags) :=
  execute (contents f k) (exitCode f k) k c

end SoraSwap.CodeMoveMachine
