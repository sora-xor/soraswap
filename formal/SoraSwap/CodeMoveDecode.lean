/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMovePaths

/-!
Decode the observed payment registers, without supplying the source
operation to the decoder. A missing output, a trap, an extra payment
or an unresolvable token cannot turn into a skipped operation.
-/
namespace SoraSwap.CodeMoveDecode
open CodeMoveSpec
open CodeMoveMachine (Cell Packet Event Result interpret)
open CodeMoveTrace (packet token units checks finish trace executed)
open Ledger (Asset Op)

variable {n : Nat} {h : Host} {c : Call n}

def account (c : Call n) : Cell → Option (Fin n)
  | .src => some c.source
  | .dst => some c.destination
  | _ => none

def asset (h : Host) (c : Call n) : Cell → Option Asset
  | .token => some c.asset
  | .cover => some h.cover
  | .options => some h.options
  | .collateral => h.market c.market
  | _ => none

def quantity (h : Host) (c : Call n) : Cell → Option Nat
  | .quantity => some c.quantity
  | .converted => h.convert c.whole
  | _ => none

def decode (h : Host) (c : Call n) (p : Packet) : Option (Op n) := do
  guard (p.scope = .raw 0 ∧ p.pc = (CodeMoveBlocks.site c.kind).transfer)
  let src ← account c p.source
  let dst ← account c p.destination
  let a ← asset h c p.asset
  let q ← quantity h c p.amount
  return ⟨a,.transfer src dst q⟩

def payment : Event → Option Packet
  | .transfer p => some p
  | _ => none

def effects (h : Host) (c : Call n) (r : Result) : Option (List (Op n)) :=
  match r.final, r.log.filterMap payment with
  | .returned, [] => some []
  | .returned, [p] => (decode h c p).map (fun o => [o])
  | _, _ => none

def proposal (h : Host) (c : Call n) : Option (List (Op n)) :=
  match outcome h c with
  | .send => some [op h c]
  | .skip => some []
  | .reject _ => none

theorem resolved (yes : outcome h c = .send) :
    decode h c (packet c.kind) = some (op h c) := by
  have a : asset h c (token c.kind) = some (selected h c) := by
    cases k : c.kind
    case margin => exact (margin_send k yes).2.2.1
    all_goals simp [token, asset, selected, k]
  have q : quantity h c (units c.kind) = some (amount h c) := by
    by_cases k : c.kind = .perps
    · simp only [units, k, ↓reduceIte, quantity]
      exact (perps_send k yes).2.2.1
    · simp [units, k, quantity, amount]
  simp [packet, decode, account, a, q, op, guard]

theorem no_payment (k : Kind) (b : Flags) : (checks k b).filterMap payment = [] := by
  obtain ⟨p,d,a,v,f,x⟩ := b
  revert p d a v f x
  cases k <;> decide +kernel

theorem decoded (h : Host) (c : Call n) :
    effects h c (trace c.kind (flags h c)) = proposal h c := by
  unfold trace
  change effects h c (finish _ _ (outcome h c)) = _
  unfold proposal
  cases e : outcome h c with
  | send => simp [finish,effects,List.filterMap_append,no_payment,List.filterMap_cons,payment,resolved e]
  | skip | reject => simp [finish,effects,List.filterMap_append,no_payment]

theorem exact_effects {f : CodeImage.File} (image : CodeMoveImage.Verified f c.kind) (h : Host) :
    (interpret f c.kind (flags h c)).bind (effects h c) = proposal h c := by
  rw [executed image]
  exact decoded h c

end SoraSwap.CodeMoveDecode
