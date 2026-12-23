/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaSelect

/-!
Resolve packets in the order they reach the host. Field 14 is the share
definition saved when the ticket opened. The projection uses its identity
with the immutable market share. Field 31 is a saved amount, independent
of the current market price or precision.
-/
namespace SoraSwap.CodeRwaDecode
open CodeRwaMachine (Result Event Cell)
open CodeRwaSelect (Encoding unit floorQuote)
open Redemption (Config State Ticket Action)

variable {n m : Nat}

def packets (log : List Event) : List (Nat × List Cell) :=
  log.filterMap fun e => match e with
    | .payment _ op args => some (op,args)
    | _ => none

def writes (log : List Event) : List (Cell × Cell) :=
  log.filterMap fun e => match e with
    | .write k v => some (k,v)
    | _ => none

structure Frame (n : Nat) where
  cfg : Config n
  actor : Fin n
  row : Option (Ticket n)
  amount : Option Nat

def frame (c : Config n) (s : State n m) (a : Fin n) : Action m → Frame n
  | .request _ q _ => ⟨c,a,none,some q⟩
  | .cancel i | .settle i => ⟨c,a,s.ticket i,none⟩
  | _ => ⟨c,a,none,none⟩

def account (f : Frame n) : Cell → Option (Fin n)
  | .authority => some f.actor
  | .subject => some f.cfg.custody
  | .field 2 => some f.cfg.controller
  | .field 13 => f.row.map (·.owner)
  | _ => none

def asset (f : Frame n) : Cell → Option Ledger.Asset
  | .field 24 | .field 14 => some f.cfg.share
  | .field 25 => some f.cfg.nav
  | _ => none

def quantity (f : Frame n) : Cell → Option Nat
  | .qty => f.amount
  | .field 16 => f.row.map (·.shares)
  | .field 31 => f.row.map (·.payout)
  | _ => none

def packet (f : Frame n) : Nat × List Cell → Option (Ledger.Op n)
  | (0x2c,[src,dst,coin,amt,.raw 0]) => do
    return ⟨← asset f coin,.transfer (← account f src) (← account f dst) (← quantity f amt)⟩
  | _ => none

def batch (f : Frame n) (r : Result) := (packets r.log).mapM (packet f)

def value (z : Encoding) (s : State n m) (slot : Nat) (f : Frame n) : Cell → Option Nat
  | .slot => some slot
  | .lit 12 => some 1
  | .lit 19 => some 3
  | .lit 52 => some 2
  | .lit 54 => some 7200
  | .field 46 => z.window
  | .field 26 => some s.price
  | .field 28 => some s.total
  | .field 18 => some s.reserved
  | .payout precision => do
    guard (precision = if z.scale.isSome then .scale else .lit 45)
    return floorQuote (unit z) (← f.amount) s.price
  | .calc op x y => do
    let u ← value z s slot f x
    let v ← value z s slot f y
    match op with
    | 0x10105 | 0x10143 => return u + v
    | 0x10144 => return u - v
    | _ => none
  | sym => quantity f sym

def change (s : State n m) (i : Fin m) (r : Ticket n) : Fin m → Option (Ticket n) :=
  fun j => if j = i then some r else s.ticket j

def store (z : Encoding) (s : State n m) (slot : Nat) (f : Frame n) :
    Action m → List (Cell × Cell) → Option (State n m)
  | .report p t h,
      [(.key 26 (.encoded 1 .market),.encoded 27 .price),
       (.key 28 (.encoded 1 .market),.encoded 17 .total),
       (.key 29 (.encoded 1 .market),.encoded 11 .status)] =>
    some {s with price := p, total := t, status := h}
  | .window k,[(.key 46 (.encoded 1 .market),.encoded 11 .period)] =>
    some {s with window := k}
  | .request i _ _,
      [(.key 18 (.encoded 1 .market),.encoded 17 reserved),
       (.key 13 (.encoded 1 .rid),.encoded 3 .authority),
       (.key 30 (.encoded 1 .rid),.encoded 1 .market),
       (.key 14 (.encoded 1 .rid),.encoded 15 (.field 24)),
       (.key 16 (.encoded 1 .rid),.encoded 17 units),
       (.key 33 (.encoded 1 .rid),.encoded 27 rate),
       (.key 31 (.encoded 1 .rid),.encoded 17 payment),
       (.key 34 (.encoded 1 .rid),.encoded 11 due),
       (.key 10 (.encoded 1 .rid),.encoded 11 tag)] => do
    let get := value z s slot f
    let held ← get reserved
    let r : Ticket n := ⟨f.actor,← get units,← get rate,← get payment,← get due,← get tag⟩
    return {s with reserved := held, ticket := change s i r}
  | .settle i,
      [(.key 28 (.encoded 1 (.field 30)),.encoded 17 outstanding),
       (.key 18 (.encoded 1 (.field 30)),.encoded 17 reserved),
       (.key 10 (.encoded 1 .rid),.encoded 11 tag)] => do
    let get := value z s slot f
    let r ← f.row
    let t ← get outstanding
    let held ← get reserved
    let h ← get tag
    return {s with total := t, reserved := held, ticket := change s i {r with status := h}}
  | .cancel i,
      [(.key 18 (.encoded 1 (.field 30)),.encoded 17 reserved),
       (.key 10 (.encoded 1 .rid),.encoded 11 tag)] => do
    let r ← f.row
    let held ← value z s slot f reserved
    let h ← value z s slot f tag
    return {s with reserved := held, ticket := change s i {r with status := h}}
  | _,_ => none

structure Proposal (n m : Nat) where
  ops : List (Ledger.Op n)
  book : State n m
  result : Option Nat

def output (f : Frame n) (op : Action m) (v : Cell) : Option (Option Nat) :=
  match op with
  | .settle _ => (quantity f v).map some
  | _ => if v = .raw 0 then some none else none

def stage (z : Encoding) (c : Config n) (s : State n m) (a : Fin n) (slot : Nat)
    (op : Action m) (r : Result) : Option (Proposal n m) := do
  let .returned v := r.final | none
  let f := frame c s a op
  let ops ← batch f r
  let book ← store z s slot f op (writes r.log)
  let result ← output f op v
  return ⟨ops,book,result⟩

def post (auth : Ledger.Admit n) (s : State n m) (p : Proposal n m) : Option (State n m) :=
  (Ledger.run auth s.ledger p.ops).map fun l => {p.book with ledger := l}

end SoraSwap.CodeRwaDecode
