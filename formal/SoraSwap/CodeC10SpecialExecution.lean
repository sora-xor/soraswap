/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SpecialImage
import SoraSwap.CodeC10SpecialMachine

/-! Complete traces of six C10 helper bodies for arbitrary external
flags. The step limit includes jumps to the abort handler. -/
namespace SoraSwap.CodeC10Special
open CodeMoveMachine (State Result Event Cell Packet)
open CodeMoveSpec (Kind Flags Outcome expected)
open CodeC10Image (File)

def fetch (p : Program) (k : Kind) (pc : Nat) : Option Nat := do
  if (site k).entry ≤ pc then p.main[pc - (site k).entry]?
  else
    guard ((site k).handler ≤ pc)
    p.abort[pc - (site k).handler]?

def run (p : Program) (k : Kind) (c : Flags) : Nat → State → Option Result
  | 0,_ => none
  | fuel+1,s => do
    let w ← fetch p k s.pc
    if w = 0x48004000 ∨ w = 0x60000004 then CodeC10SpecialMachine.finish s w
    else run p k c fuel (← CodeC10SpecialMachine.step k (site k).zero (site k).count c s w)

def execute (p : Program) (k : Kind) (c : Flags) :=
  run p k c 144 { CodeMoveMachine.initial k with pc := (site k).entry }

def interpret (f : File) (k : Kind) (c : Flags) := execute (extract f k) k c

def token : Kind → Cell
  | .cover => .cover
  | .options => .options
  | .margin => .collateral
  | _ => .token

def units (k : Kind) : Cell := if k = .perps then .converted else .quantity

def packet (k : Kind) : Packet :=
  ⟨(site k).transfer,.src,.dst,token k,units k,.raw 0⟩

def compareAccounts : List Event := [.publish .src,.publish .dst]

def checks (k : Kind) (c : Flags) : List Event :=
  match k with
  | .margin =>
    [.lookup 24] ++ if c.asset then
      [.lookup 21] ++ if c.vault then [.lookup 24,.allocate] else []
    else []
  | .cover => compareAccounts ++ if c.different then [.lookup 46] else []
  | .operators => compareAccounts
  | .options => if c.positive then
      compareAccounts ++ if c.different then [.lookup 40] else []
    else []
  | .perps => if c.positive then
      compareAccounts ++ if c.different then [.publish .whole,.convert,.allocate] else []
    else []
  | _ => if c.positive then compareAccounts else []

def finish (k : Kind) (pre : List Event) : Outcome → Result
  | .skip => ⟨.returned,pre⟩
  | .reject code =>
    ⟨.aborted (site k).table code,pre ++ [.publish (.lit (site k).table)]⟩
  | .send => ⟨.returned,pre ++ [.publish .src,.publish .dst,.publish (token k),
      .publish (units k),.publish (.raw 0),.transfer (packet k)]⟩

def trace (k : Kind) (c : Flags) :=
  finish k (checks k c) (expected k c)

def path (k : Kind) (c : Flags) :=
  execute (program k) k c = some (trace k c)

instance (k : Kind) (c : Flags) : Decidable (path k c) := by unfold path; infer_instance

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

theorem paths (k : Kind) (mem : k ∈ kinds) (c : Flags) : path k c := by
  obtain ⟨p,d,a,v,f,x⟩ := c
  revert p d a v f x
  cases k <;> first | contradiction | decide +kernel

theorem executed {file : File} {k : Kind} (image : Verified file k) (c : Flags) :
    interpret file k c = some (trace k c) := by
  rw [interpret,image.code]
  exact paths k image.member c

end SoraSwap.CodeC10Special
