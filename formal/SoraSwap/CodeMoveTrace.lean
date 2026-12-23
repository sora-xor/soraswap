/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveStep

/-!
The complete observable trace of each helper under the projected host.
Account equality publishes both operands even on a self-transfer abort.
The seed and perps helpers can skip after publishing the same pair.
-/
namespace SoraSwap.CodeMoveTrace
open CodeMoveMachine
open CodeMoveBlocks (site words trap)
open CodeMoveSpec (Kind Flags expected Outcome)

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
    [.lookup 33] ++ if c.asset then
      [.lookup 23] ++ if c.vault then [.lookup 33,.allocate] else []
    else []
  | .cover => compareAccounts ++ if c.different then [.lookup 46] else []
  | .operators => compareAccounts
  | .options => if c.positive then
      compareAccounts ++ if c.different then [.lookup 50] else []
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
  execute (words k) (if k = .seed then [] else trap) k c = some (trace k c)

instance (k : Kind) (c : Flags) : Decidable (path k c) := by unfold path; infer_instance

end SoraSwap.CodeMoveTrace
