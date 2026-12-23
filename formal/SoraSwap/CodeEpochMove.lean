/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochReplay
import SoraSwap.AuctionSettlement

/-! The two tests in move_asset_if_needed suffice for its complete
symbolic trace. Check their operands, the equality operand order, the
default transfer scope, and the exact abort code as well as the packet. -/
namespace SoraSwap.CodeEpochMove
open CodeEpochMachine CodeEpochBlocks
open Ledger (Asset Op)
open AuctionSettlement.Projection (leg)

def positive := Event.test 2858 0x1014e .qty (.lit 34)
def equal := Event.test 2865 0x5f .dst .src
def packet := Event.payment 2895 0x2c [.src,.dst,.asset,.qty,.raw 0]

def replies (pay same : Bool) : Host := fun e =>
  if e = positive then some pay else if e = equal then some same else none

def expected (pay same : Bool) : Result :=
  if !pay then ⟨.returned [.raw 0],[positive]⟩
  else
    let prefixLog := [positive,.publish .src,.publish .dst,equal]
    if same then ⟨.aborted 3 36,prefixLog ++ [.publish (.lit 3)]⟩
    else ⟨.returned [.raw 0],prefixLog ++
      [.publish .src,.publish .dst,.publish .asset,.publish .qty,.publish (.raw 0),packet]⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem traces (pay same : Bool) :
    invoke known .move (replies pay same) = some (expected pay same) := by
  cases pay <;> cases same <;> decide +kernel

/-- The host need not answer the equality test for a zero amount.
Unqueried values, storage, and unrelated credentials have no influence. -/
theorem replay {p : Program} (code : p = known) {host : Host} {pay same : Bool}
    (qty : host positive = some pay) (eq : pay = true → host equal = some same) :
    invoke p .move host = some (expected pay same) := by
  subst p
  apply (CodeEpochReplay.replay (traces pay same)).2
  intro e mem observed
  cases pay <;> cases same <;> simp [expected] at mem
  all_goals
    simp only [positive,equal,packet] at mem qty eq
    grind [replies,positive,equal,CodeEpochReplay.query]

variable {n : Nat} {p : Program} {host : Host}

def Answers (h : Host) (src dst : Fin n) (q : Nat) : Prop :=
  h positive = some (decide (0 < q)) ∧
    (0 < q → h equal = some (decide (dst = src)))

theorem answered {src dst : Fin n} {q : Nat} (code : p = known)
    (h : Answers host src dst q) :
    invoke p .move host = some (expected (decide (0 < q)) (decide (dst = src))) :=
  replay code h.1 (fun yes => h.2 (of_decide_eq_true yes))

def payments (r : Result) : List Event :=
  r.log.filter fun e => match e with
    | .payment .. => true
    | _ => false

def exposed (r : Result) : List Cell :=
  r.log.filterMap fun e => match e with
    | .publish v => some v
    | _ => none

def inspect (p : Program) (h : Host) (src dst : Fin n) (coin : Asset) (q : Nat) :
    Option (List (Op n)) := do
  let r ← invoke p .move h
  guard (r.final = .returned [.raw 0])
  (payments r).mapM fun e => do
    guard (e = packet)
    return ⟨coin,.transfer src dst q⟩

theorem checked {src dst : Fin n} {q : Nat} (code : p = known)
    (h : Answers host src dst q) (coin : Asset) :
    inspect p host src dst coin q =
      if 0 < q ∧ src = dst then none else some (leg src dst coin q) := by
  unfold inspect
  rw [answered code h]
  by_cases pos : 0 < q <;> by_cases same : dst = src <;>
    simp [expected,payments,positive,equal,packet,leg,pos,same,Ne.symm,guard]

theorem publication {src dst : Fin n} {q : Nat} (code : p = known)
    (h : Answers host src dst q) {r : Result} (ran : invoke p .move host = some r) :
    (exposed r = if 0 < q then
      if dst = src then [.src,.dst,.lit 3]
      else [.src,.dst,.src,.dst,.asset,.qty,.raw 0]
    else []) ∧
    (payments r = if 0 < q ∧ dst ≠ src then [packet] else []) ∧
    (r.final = .aborted 3 36 ↔ 0 < q ∧ dst = src) := by
  rw [answered code h] at ran
  cases Option.some.inj ran
  by_cases pos : 0 < q <;> by_cases same : dst = src <;>
    simp [exposed,payments,positive,equal,packet,expected,pos,same]

theorem independent {src dst : Fin n} {q : Nat} {other : Host} (code : p = known)
    (a : Answers host src dst q) (b : Answers other src dst q) :
    invoke p .move host = invoke p .move other := by
  rw [answered code a,answered code b]

/-- The same artifact has the same seven direct callers of this helper.
This counts call sites even when path conditions rule out a call. -/
def calls (p : Program) : List Nat :=
  p.sections.flatMap fun (start,block) =>
    (block.zipIdx start).filterMap fun (w,pc) =>
      if CodeC10Control.control pc w = .call Frame.move.entry then some pc else none

theorem callers (code : p = known) :
    calls p = [576,661,4189,4213,4960,4984,5220] := by
  subst p
  decide +kernel

end SoraSwap.CodeEpochMove
