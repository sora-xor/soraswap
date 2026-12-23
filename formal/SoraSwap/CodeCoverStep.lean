/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverServices

/-! Step through each cover asset frame, its call interfaces and the common
abort code by fetching words from their certified image offsets. -/
namespace SoraSwap.CodeCoverMachine
open CodeCoverBlocks

def immAdd (v : Cell) (y : Nat) : Option Cell := do
  if y = 0 then return v
  match v with
  | .raw 0 =>
    guard (y < 128)
    return .raw y
  | .ptr i => return .ptr (offset i y)
  | _ => none

def helper : Nat → Option Frame
  | 1 => some .ownerCheck
  | 43 => some .existsCheck
  | 150 => some .close
  | 1018 => some .balance
  | 2002 => some .move
  | 2525 => some .pay
  | _ => none

def prepare (s : State) (dest : Nat) : Option (Event × Nat) := do
  let f ← helper dest
  let .ptr target := s.reg 12 | none
  let arity := (inputs f).length
  guard (s.reg 11 = .raw arity ∧ s.reg 13 = .raw f.width)
  let .ptr base := s.reg 31 | none
  guard (64 ≤ base ∧ target % 8 = 0 ∧ base ≤ target ∧ target + 8 ≤ 512)
  let args ← if arity = 0 then do
      guard (s.reg 10 = .raw 0)
      pure []
    else do
      let .ptr source := s.reg 10 | none
      guard (source % 8 = 0 ∧ base ≤ source ∧ source + 8*arity ≤ 512 ∧
        (target < source ∨ source + 8*arity ≤ target))
      pure ((List.range arity).map (fun i => s.mem (source + 8*i)))
  guard (!args.contains .missing)
  return (.call (s.pc-1) f args,target)

def call (s : State) (dest : Nat) : Option State := do
  let (e,i) ← prepare s dest
  return {s.record e with
    bank := fun j => if j = 10 then .ptr i else if j = 11 then .raw 1
      else if j = 31 ∨ (j ≠ 1 ∧ j ∈ saved) then s.reg j else .missing
    mem := fun j => if j = i then .out (s.pc-1) else s.mem j}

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
  | 0x0e =>
    let .raw a := s.reg x | none
    let .raw b := s.reg y | none
    return t.put d (.raw (a == b).toNat)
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
    let k ← CodeCoverABI.constants.lookup imm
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
    if d = 1 then call t dest else return {t with pc := dest}
  | 0x60 | 0x62 => service host t w
  | _ => none

def run (body : Program) (a : Frame) (host : Host) : Nat → State → Option Result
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

def invoke (body : Program) (a : Frame) (host : Host) := run body a host 1120 (initial a)

def execute (body : Program) (p : Path) := invoke body p.frame (answer p)

def interpret (f : CodeImage.File) (p : Path) := execute (load f) p

end SoraSwap.CodeCoverMachine
