/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowSpec
import SoraSwap.EscrowExecution

/-! Pre-call state at one escrow key. A trigger reads its key and
condition from the event, never from the signed arguments. The image
assumes the escrow and intent books use distinct storage. -/
namespace SoraSwap.CodeEscrowSelect
open CodeEscrowBlocks (Action)
open CodeEscrowMachine (Path Exit Leg)
open EscrowExecution (Context Call)
open Escrow (Config State Row)

variable {n : Nat}

structure Frame (n : Nat) where
  method : Action
  caller : Fin n
  custody : Fin n
  slot : Nat
  subject : Nat
  eventId : Option Nat
  eventCode : Option Int
  taker : Fin n
  asset : Nat
  qty : Nat
  expiry : Int
  code : Int
  row : Option (Row n)

def base (c : Config n) (ctx : Context n) (s : State n) (i : Nat) (m : Action) : Frame n :=
  ⟨m,ctx.actor,c.custody,ctx.slot,i,ctx.eventId,ctx.eventCode,ctx.actor,0,0,0,0,s.book i⟩

def input (c : Config n) (ctx : Context n) (s : State n) (i : Nat) : Call n → Option (Frame n)
  | .openEscrow a coin q h d =>
    some {base c ctx s i .create with taker := a,asset := coin,qty := q,expiry := h,code := d}
  | .accept code => some {base c ctx s i .accept with code}
  | .trigger => some (base c ctx s (ctx.eventId.getD 0) .trigger)
  | .cancel => some (base c ctx s i .cancel)
  | .refund => some (base c ctx s i .refund)
  | _ => none

def stored (r : Row n) : Fin n × Nat :=
  match r.terms.kind with
  | .escrow a d => (a,d)
  | .intent .. => (r.terms.owner,0)

def leg (v a : Fin n) (q : Nat) : Leg :=
  if q = 0 then .zero else if a = v then .self else .paid

def create (f : Frame n) : CodeEscrowMachine.Create :=
  if f.row.isSome then .duplicate
  else if f.qty = 0 then .zero
  else if f.expiry ≠ 0 ∧ f.expiry < f.slot then .expired
  else if f.code ≤ 0 then .invalid (f.expiry != 0)
  else if f.caller = f.custody then .self (f.expiry != 0)
  else .paid (f.expiry != 0)

def take (f : Frame n) (b : Bool) (code : Int) : Path :=
  match f.row with
  | none => .gap (if b then .trigger else .accept) .maker
  | some r =>
    let timed := r.terms.expiry != 0
    if r.result.isSome then .take b .closed
    else if (stored r).2 ≠ code then .take b .mismatch
    else if r.terms.expiry ≠ 0 ∧ r.terms.expiry < f.slot then .take b .expired
    else if !b ∧ f.caller ≠ (stored r).1 then .wrong timed
    else .take b (.transfer timed (leg f.custody (stored r).1 r.terms.amount))

def cancel (f : Frame n) : Path :=
  match f.row with
  | none => .gap .cancel .maker
  | some r =>
    if f.caller ≠ r.terms.owner then .cancel .wrong
    else if r.result.isSome then .cancel .closed
    else .cancel (.transfer (leg f.custody r.terms.owner r.terms.amount))

def refund (f : Frame n) : Path :=
  match f.row with
  | none => .gap .refund .maker
  | some r =>
    if r.result.isSome then .refund .closed
    else if r.terms.expiry = 0 then .refund .noExpiry
    else if f.slot ≤ r.terms.expiry then .refund .live
    else .refund (.transfer (leg f.custody r.terms.owner r.terms.amount))

def select (f : Frame n) : Path :=
  match f.method with
  | .create => .create (create f)
  | .accept => take f false f.code
  | .trigger =>
    if f.eventId.isNone then .invalid false
    else match f.eventCode with
      | none => .invalid true
      | some code => take f true code
  | .cancel => cancel f
  | .refund => refund f
  | .config => .config
  | .main => .main
  | .state => .state f.row.isSome

theorem entry (f : Frame n) : (select f).action = f.method := by
  cases m : f.method <;> simp only [select,m,take,cancel,refund] <;>
    repeat' first | rfl | split | contradiction

end SoraSwap.CodeEscrowSelect
