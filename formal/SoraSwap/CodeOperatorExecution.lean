/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorDecode
import SoraSwap.CodeOperatorSelect

/-! Resolve decoded payments, edits and the return buffer against the
pre-call service. The two bookkeeping balances track transfers for this
service, independently of balances at accounts shared with other services. -/
namespace SoraSwap.CodeOperatorExecution
open CodeOperatorSelect (Frame select)
open CodeOperatorMachine (Cell)
open CodeOperatorDecode (Packet Edit Raw expected)
open OperatorExecution (Flow Plan Service)
open Staking.Operator (Event)

variable {n : Nat}

inductive Change (n : Nat) where
  | register (r : Service n)
  | delay (slots : Nat)
  | act (next : Service n) (event : Event)

structure Proposal (n : Nat) where
  change : Change n
  flow : Flow n
  amount : Option Nat
  health : Option Int

def level := (5000 : Int) * 10^28
def maximum := (10000 : Int) * 10^28

def transfer (f : Frame n) : Option Packet → Option (Flow n)
  | none => some .none
  | some (.authority,.field (.key 14 _),.field (.key 13 _),.qty) => do
    let r ← f.row
    return .deposit r.terms.bond f.actor r.terms.bondVault f.qty
  | some (.authority,.field (.key 6 _),.field (.key 4 _),.qty) => do
    let r ← f.row
    return .deposit r.terms.fee f.actor r.terms.feeVault f.qty
  | some (.field (.key 14 _),.authority,.field (.key 13 _),.field (.key 29 _)) => do
    let r ← f.row
    return .release r.terms.bond r.terms.bondVault f.actor r.funds.pending
  | some (.field (.key 6 _),.authority,.field (.key 4 _),.field (.key 9 _)) => do
    let r ← f.row
    return .release r.terms.fee r.terms.feeVault f.actor r.funds.fees
  | _ => none

def payment : Flow n → Nat
  | .deposit _ _ _ q | .release _ _ _ q => q
  | .none => 0

def read (f : Frame n) : Cell → Option (Option Nat)
  | .raw 0 => some none
  | .field (.key 9 _) => f.row.map fun r => some r.funds.fees
  | .field (.key 29 _) => f.row.map fun r => some r.funds.pending
  | _ => none

def write (f : Frame n) (flow : Flow n) : Edit → Option (Change n)
  | .register => some (.register ⟨f.terms,Staking.Operator.initial,0⟩)
  | .delay => some (.delay f.slot.toNat)
  | .accrue => do
    let r ← f.row
    let u := r.funds
    let next := {u with fees := u.fees + f.qty,feeCash := u.feeCash + payment flow}
    return .act {r with funds := next} (.accrue f.qty)
  | .claim => do
    let r ← f.row
    let u := r.funds
    let next := {u with fees := 0,feeCash := u.feeCash - payment flow}
    return .act {r with funds := next} (.claim f.actor.val u.fees)
  | .withdraw => do
    let r ← f.row
    let u := r.funds
    let next := {u with pending := 0,bondCash := u.bondCash - payment flow}
    return .act {r with funds := next} (.withdraw f.actor.val f.now u.pending)
  | .bond clear => do
    let r ← f.row
    let u := r.funds
    let next := {u with
      bonded := u.bonded + f.qty
      bondCash := u.bondCash + payment flow
      jailed := if clear then false else u.jailed}
    return .act {r with funds := next} (.bond f.actor.val f.qty)
  | .heartbeat jailed => do
    let r ← f.row
    let next := {r.funds with healthy := decide (f.health ≥ level),jailed}
    return .act {r with funds := next,last := f.slot.toNat} (.heartbeat f.actor.val)
  | .request prior configured jail => do
    let r ← f.row
    let u := r.funds
    let slots ← if configured then f.delay else some 7200
    let next := {u with
      bonded := u.bonded - f.qty
      pending := (if prior then u.pending else 0) + f.qty
      due := f.now + slots
      jailed := if jail then true else u.jailed}
    return .act {r with funds := next} (.request f.actor.val f.now f.qty)

def reading (f : Frame n) : Edit → Option Int
  | .heartbeat _ => some f.health
  | .register => some maximum
  | _ => none

def resolve (f : Frame n) (raw : Raw) : Option (Proposal n) := do
  let flow ← transfer f raw.transfer
  return ⟨← write f flow raw.edit,flow,← read f raw.returned,reading f raw.edit⟩

def dry (f : Frame n) := (expected (select f)).bind (resolve f)

end SoraSwap.CodeOperatorExecution
