/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentSpec
import SoraSwap.EscrowExecution

/-! Typed arguments, signed validation fields, ledger scales and one
intent row. A registry entry may be missing or present with no scale. -/
namespace SoraSwap.CodeIntentSelect
open CodeIntentBlocks (Action)
open CodeIntentMachine (Path Leg Delivery Create)
open EscrowExecution (Context Call)
open Escrow (Config State Row)

variable {n : Nat}

abbrev Registry := Ledger.Asset → Option (Option Nat)

def explicit (m : Registry) (a : Nat) := (m a).join.isSome

def tick (m : Registry) (a : Nat) := 10 ^ (28 - (m a).join.getD 28)

def exactAt (m : Registry) (a q : Nat) := q / tick m a * tick m a = q

instance (m : Registry) (a q : Nat) : Decidable (exactAt m a q) := by
  unfold exactAt; infer_instance

def Consistent (m : Registry) (c : Config n) :=
  ∀ a, (m a).isSome ∧ tick m a = c.tick a

structure Frame (n : Nat) where
  method : Action
  caller : Fin n
  custody : Fin n
  fees : Fin n
  slot : Nat
  subject : Nat
  asset : Nat
  output : Nat
  qty : Nat
  minimum : Nat
  bps : Int
  deadline : Int
  nonce : Int
  amountOut : Nat
  market : Registry
  row : Option (Row n)

def base (m : Registry) (c : Config n) (ctx : Context n) (s : State n) (i : Nat)
    (a : Action) : Frame n :=
  ⟨a,ctx.actor,c.custody,c.fees,ctx.slot,i,0,0,0,0,0,0,0,0,m,s.book i⟩

def input (m : Registry) (c : Config n) (ctx : Context n) (s : State n) (i : Nat) :
    Call n → Option (Frame n)
  | .openIntent asset output qty minimum bps deadline nonce =>
    some {base m c ctx s i .create with asset,output,qty,minimum,bps,deadline,nonce}
  | .fill amountOut => some {base m c ctx s i .fill with amountOut}
  | .cancel => some (base m c ctx s i .cancel)
  | _ => none

structure Terms where
  output : Nat
  minimum : Nat
  bps : Nat
  nonce : Nat

def stored (r : Row n) : Terms :=
  match r.terms.kind with
  | .intent a q b i => ⟨a,q,b,i⟩
  | .escrow .. => ⟨0,0,0,0⟩

def settlement (r : Row n) : Option (Fin n × Nat × Nat × Nat) :=
  match r.result with
  | some ⟨solver,slot,.filled q fee⟩ => some (solver,slot,q,fee)
  | _ => none

def cost (m : Registry) (r : Row n) :=
  Pricing.down (r.terms.amount * (stored r).bps) 10000 (tick m r.terms.asset)

def leg (v a : Fin n) (q : Nat) : Leg :=
  if q = 0 then .zero else if a = v then .self else .paid

def delivery (solver maker : Fin n) (q : Nat) : Delivery :=
  if solver = maker then .same else if q = 0 then .zero else .paid

def create (f : Frame n) : Create :=
  let d := explicit f.market f.asset
  if f.row.isSome then .duplicate
  else if f.asset = f.output then .same
  else if f.qty = 0 then .zero
  else if f.minimum = 0 then .small
  else if f.bps < 0 then .negative
  else if 10000 < f.bps then .excessive
  else if f.deadline < f.slot then .late
  else if f.nonce < 0 then .nonce
  else if !(f.market f.asset).isSome then .missing
  else if ¬exactAt f.market f.asset f.qty then .bad d
  else .deposit d (decide (f.caller = f.custody))

def cancel (f : Frame n) : Path :=
  match f.row with
  | none => .gap false .maker
  | some r =>
    if f.caller ≠ r.terms.owner then .cancel .wrong
    else if r.result.isSome then .cancel .closed
    else .cancel (.transfer (leg f.custody f.caller r.terms.amount))

def fill (f : Frame n) : Path :=
  match f.row with
  | none => .gap true .maker
  | some r =>
    let a := r.terms.asset
    let b := (stored r).output
    let d := explicit f.market a
    let e := explicit f.market b
    let fee := cost f.market r
    if r.result.isSome then .fill .closed
    else if f.amountOut < (stored r).minimum then .fill .low
    else if r.terms.expiry < f.slot then .fill .late
    else if f.caller = f.custody then .fill .self
    else if !(f.market a).isSome then .fill .missing
    else if ¬exactAt f.market a r.terms.amount then .fill (.bad d)
    else if !(f.market b).isSome then .fill (.missingOutput d)
    else if ¬exactAt f.market b f.amountOut then .fill (.badOutput d e)
    else .fill (.settle d e (delivery f.caller r.terms.owner f.amountOut)
      (decide (0 < r.terms.amount - fee)) (leg f.custody f.fees fee))

def select (f : Frame n) : Path :=
  match f.method with
  | .init => .init (decide (f.custody = f.fees))
  | .create => .create (create f)
  | .cancel => cancel f
  | .fill => fill f
  | .state => .state f.row.isSome (f.row.bind settlement).isSome
  | .main => .main
  | .config => .config

theorem entry (f : Frame n) : (select f).action = f.method := by
  cases m : f.method <;> simp only [select,m,cancel,fill] <;>
    repeat' first | rfl | split | contradiction

end SoraSwap.CodeIntentSelect
