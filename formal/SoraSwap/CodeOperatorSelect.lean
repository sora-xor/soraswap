/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorSpec
import SoraSwap.OperatorExecution

/-! Host inputs for a single invocation. An unbond pair is initially
absent. A release clears the amount and retains the deadline. -/
namespace SoraSwap.CodeOperatorSelect
open CodeOperatorBlocks (Action)
open CodeOperatorMachine (Path Register Delay Accrue Bond Claim Beat Request Withdraw)
open OperatorExecution (Terms Service Context State Task Call)

variable {n m : Nat}

def tick (digits : Option Nat) := 10 ^ (28 - digits.getD 28)

def recorded (r : Service n) := decide (0 < r.funds.pending ∨ 0 < r.funds.due)

structure Frame (n : Nat) where
  method : Action
  actor : Fin n
  now : Nat
  terms : Terms n
  qty : Nat
  slot : Int
  health : Int
  delay : Option Nat
  row : Option (Service n)
  found : Bool
  digits : Option Nat

def base (ctx : Context n) (delay : Option Nat) (row : Option (Service n))
    (method : Action) : Frame n :=
  ⟨method,ctx.actor,ctx.now,⟨ctx.actor,0,ctx.actor,0,ctx.actor,0⟩,0,0,0,delay,row,false,none⟩

def active (ctx : Context n) (delay : Option Nat) (row : Option (Service n))
    (found : Bool) (digits : Option Nat) (task : Task) : Frame n :=
  let make := base ctx delay row
  match task with
  | .bond q => {make .bond with qty := q}
  | .request q => {make .request with qty := q,found,digits}
  | .withdraw => make .withdraw
  | .accrue q => {make .accrue with qty := q}
  | .claim => make .claim
  | .heartbeat slot h => {make .heartbeat with slot,health := h}

abbrev Registry := Ledger.Asset → Option (Option Nat)

def definition (assets : Registry) (row : Option (Service n)) :=
  row.bind fun r => assets r.terms.bond

def input (assets : Registry) (ctx : Context n) (s : State n m) : Call n m → Frame n
  | .register i terms => {base ctx s.delay (s.book i) .register with terms}
  | .setDelay slots => {base ctx s.delay none .delay with slot := slots}
  | .act i task =>
    let defn := definition assets (s.book i)
    active ctx s.delay (s.book i) defn.isSome defn.join task

def Frame.previous (f : Frame n) := f.row.any recorded

def registration (f : Frame n) : Register :=
  if f.row.isSome then .duplicate else if f.terms.minimum = 0 then .zero else .saved

def delay (f : Frame n) : Delay :=
  if f.slot < 1 then .low else if 1000000 < f.slot then .high else .saved

def accrual (f : Frame n) : Accrue :=
  match f.row with
  | none => .absent
  | some r =>
    if f.qty = 0 then .zero else if f.actor = r.terms.feeVault then .self else .paid

def bond (f : Frame n) : Bond :=
  match f.row with
  | none => .absent
  | some r =>
    if r.terms.owner ≠ f.actor then .wrong
    else if f.qty = 0 then .zero
    else if f.actor = r.terms.bondVault then .self
    else if r.funds.bonded + f.qty < r.terms.minimum then .small
    else if !r.funds.healthy then .sick
    else .active

def claim (f : Frame n) : Claim :=
  match f.row with
  | none => .absent
  | some r =>
    if r.terms.owner ≠ f.actor then .wrong
    else if r.funds.jailed then .jailed
    else if r.funds.fees = 0 then .zero
    else if r.terms.feeVault = f.actor then .self
    else .paid

def heartbeat (f : Frame n) : Beat :=
  match f.row with
  | none => .absent
  | some r =>
    if r.terms.owner ≠ f.actor then .wrong
    else if r.funds.bonded < r.terms.minimum then .small
    else if f.slot ≤ r.last then .stale
    else if f.now < f.slot then .future
    else if f.health < 0 then .low
    else if 10000 * 10^28 < f.health then .high
    else if f.health < 5000 * 10^28 then .jailed
    else .active

def request (f : Frame n) : Request :=
  match f.row with
  | none => .absent
  | some r =>
    if r.terms.owner ≠ f.actor then .wrong
    else if f.qty = 0 then .zero
    else if r.funds.bonded < f.qty then .short
    else if !f.found then .missing
    else if f.qty / tick f.digits * tick f.digits ≠ f.qty then .bad f.digits.isSome
    else .saved f.digits.isSome (recorded r) f.delay.isSome
      (decide (r.funds.bonded - f.qty < r.terms.minimum))

def withdraw (f : Frame n) : Withdraw :=
  match f.row with
  | none => .absent
  | some r =>
    if r.terms.owner ≠ f.actor then .wrong
    else if r.funds.pending = 0 then .zero (recorded r)
    else if f.now < r.funds.due then .early
    else if r.terms.bondVault = f.actor then .self
    else .paid

def select (f : Frame n) : Path :=
  match f.method with
  | .main => .main
  | .state => .state f.row.isSome
  | .unbond => .unbond f.previous f.delay.isSome
  | .register => .register (registration f)
  | .delay => .delay (delay f)
  | .accrue => .accrue (accrual f)
  | .bond => .bond (bond f)
  | .claim => .claim (claim f)
  | .heartbeat => .heartbeat (heartbeat f)
  | .request => .request (request f)
  | .withdraw => .withdraw (withdraw f)

theorem entry (f : Frame n) : (select f).action = f.method := by
  cases h : f.method <;> simp only [select,h] <;> rfl

end SoraSwap.CodeOperatorSelect
