/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochPosting
import SoraSwap.CodeEpochSubmit
import SoraSwap.CodeEpochCancel

/-!
Interpret the argument vector of the caller's sole asset call.
Use the submitted quantity for a deposit. For a cancellation the
amount helper must read field 64 of the same order. The application
model supplies the values of contract storage and the authority.
-/
namespace SoraSwap.CodeEpochBind
open CodeEpochMachine CodeEpochOrder
open CodeEpochBlocks (known load Program)
open CodeC10Policy (Loaded)
open AuctionPosted (Manager)
open Ledger (Op)
open CodeEpochMove (Answers inspect)
variable {n : Nat}

def movements (r : Result) := r.log.filter fun v => match v with
  | .call _ .move _ | .payment .. => true
  | _ => false

def account (c : Manager n) (actor : Fin n) : Cell → Option (Fin n)
  | .authority => some actor
  | .field (.lit 28) => some c.pool.vault
  | _ => none

def coin (c : Manager n) : Cell → Option Nat
  | .field (.lit 29) => some c.pool.quote
  | .field (.lit 33) => some c.pool.base
  | _ => none

def quantity (p : Program) (readHost : Host) (q : Nat) : Frame → Cell → Option Nat
  | .root .submit,.qty => some q
  | .root .cancel,.out 416 => do
    let r ← invoke p .amount readHost
    guard (r = amountLog)
    return q
  | _,_ => none

def execute (p : Program) (c : Manager n) (actor : Fin n) (q : Nat)
    (f : Frame) (main readHost move : Host) : Option (List (Op n)) := do
  let r ← invoke p f main
  guard (r.final = .returned [.raw 0])
  let [.call _ .move [payer,payee,token,units]] := movements r | none
  inspect p move (← account c actor payer) (← account c actor payee)
    (← coin c token) (← quantity p readHost q f units)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem incoming (bid reuse : Bool) :
    movements (CodeEpochSubmit.submitted bid reuse) = [CodeEpochSubmit.funding bid] := by
  cases bid <;> cases reuse <;> decide +kernel

theorem outgoing (bid : Bool) :
    movements (CodeEpochCancel.cancelled bid) = [CodeEpochCancel.refund bid] := by
  cases bid <;> decide +kernel

variable {x : Loaded} {c : Manager n} {actor : Fin n} {q : Nat} {main move : Host}

theorem submit (ok : CodeEpochImage.Checked x) (bid reuse : Bool)
    (path : Agrees main (CodeEpochSubmit.replies bid reuse true) (CodeEpochSubmit.submitted bid reuse))
    (readHost : Host) :
    execute (load x.file) c actor q (.root .submit) main readHost move =
      inspect (load x.file) move actor c.pool.vault (if bid then c.pool.quote else c.pool.base) q := by
  unfold execute
  rw [CodeEpochSubmit.replay ok bid reuse path]
  cases bid <;> cases reuse <;> rfl

theorem cancel (ok : CodeEpochImage.Checked x) (bid : Bool)
    (path : Agrees main (CodeEpochCancel.replies bid) (CodeEpochCancel.cancelled bid))
    {readHost : Host} (read : Agrees readHost present amountLog) :
    execute (load x.file) c actor q (.root .cancel) main readHost move =
      inspect (load x.file) move c.pool.vault actor (if bid then c.pool.quote else c.pool.base) q := by
  have amt : quantity (load x.file) readHost q (.root .cancel) (.out 416) = some q := by
    simp [quantity,actual ok principal read,guard]
  unfold execute
  rw [CodeEpochCancel.replay ok bid path]
  cases bid
  all_goals
    change (quantity (load x.file) readHost q (.root .cancel) (.out 416)).bind _ = _
    rw [amt]
    rfl

end SoraSwap.CodeEpochBind
