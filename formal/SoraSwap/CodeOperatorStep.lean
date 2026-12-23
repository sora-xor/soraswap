/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorServices

/-! Step through the operator frame, its nested calls and the common
abort code by fetching words from their certified image offsets. -/
namespace SoraSwap.CodeOperatorMachine
open CodeOperatorBlocks

def immAdd (v : Cell) (y : Nat) : Option Cell := do
  if y = 0 then return v
  match v with
  | .raw 0 =>
    guard (y < 128)
    return .raw y
  | .ptr i => return .ptr (offset i y)
  | _ => none

def step (host : Host) (s : State) (w : Nat) : Option State := do
  let op := w >>> 24
  let d := (w >>> 16) % 256
  let x := (w >>> 8) % 256
  let y := w % 256
  let imm := w % 65536
  let t := {s with pc := s.pc + 1}
  match op with
  | 0x01 =>
    let .ptr a := s.reg x | none
    let .raw b := s.reg y | none
    return t.put d (.ptr ((a+b)%18446744073709551616))
  | 0x20 => return t.put d (← immAdd (s.reg x) y)
  | 0x23 =>
    let .raw b := s.reg x | none
    return t.put d (.raw (b ^^^ y))
  | 0x0f =>
    guard (s.reg y = .raw 0)
    match s.reg x with
    | .blob _ => return t.put d (.raw 1)
    | .raw 0 => return t.put d (.raw 0)
    | _ => none
  | 0x30 => return t.put d (← read s (s.reg x) y)
  | 0x31 => store t (s.reg d) y (s.reg x)
  | 0x34 => return t.put d (.lit imm)
  | 0x35 =>
    let k ← CodeOperatorABI.constants.lookup imm
    return t.put d (.raw k)
  | 0x40 | 0x41 =>
    let .raw a := s.reg d | none
    let .raw b := s.reg x | none
    guard (y < 128)
    if (op == 0x40) == (a == b) then return {s with pc := s.pc+y}
    return t
  | 0x46 =>
    guard (d ≤ 1 ∧ (imm < 32768 ∨ 65536 ≤ s.pc+imm))
    let dest := if imm < 32768 then s.pc+imm else s.pc+imm-65536
    if d = 1 then
      let arity := if dest = 1314 then 4 else if dest = 2368 ∨ dest = 2377 then 0 else 1
      guard (s.reg 11 = .raw arity ∧ s.reg 13 = .raw 1)
    let u := if d = 1 then t.put d (.ret t.pc) else t
    return {u with pc := dest}
  | 0x48 =>
    guard (w = 0x48000100 ∧ s.reg 11 = .raw 1)
    let .ret caller := s.reg 1 | none
    return {t with pc := caller}
  | 0x60 | 0x62 => service host t w
  | _ => none

def run (body : Program) (a : Action) (host : Host) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← body.fetch s.pc
    if w = 0x48000100 ∧ s.reg 1 = .saved 1 then
      guard (restored a s)
      let out := (List.range a.width).map (fun i => s.mem (704+8*i))
      guard (!out.contains .missing)
      return ⟨.returned out,s.events.reverse⟩
    if w = 0x60000004 then
      let .lit table := s.reg 10 | none
      let .raw id := s.reg 11 | none
      guard ([12,13,14,15].all (fun i => s.reg i == .raw 0))
      return ⟨.aborted table id,s.events.reverse⟩
    run body a host fuel (← step host s w)

def invoke (body : Program) (a : Action) (host : Host) := run body a host 1200 (initial a)

def execute (body : Program) (p : Path) := invoke body p.action (answer p)

def interpret (f : CodeImage.File) (p : Path) := execute (load f) p

end SoraSwap.CodeOperatorMachine
