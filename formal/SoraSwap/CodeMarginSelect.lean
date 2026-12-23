/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginSpec
import SoraSwap.CodeMarginHistory

/-! Select the concrete branch from a market, an account and the
authenticated inputs. A missing approval and an explicit zero have
the same numerical meaning and distinct storage observations. -/
namespace SoraSwap.CodeMarginSelect
open CodeMarginBlocks (Action)
open CodeMarginMachine (Register Configure Deposit Withdraw Approve Lock Release Liquidate Recalc Path)
open CodeMarginHistory (Attempt)
open MarginExecution (Config Account State)
open MarginExecution.Projection (empty recalc)
open Markets.Margin (S seize)

variable {n k : Nat}

def tick (scale : Option Nat) := 10 ^ (28 - scale.getD 28)

def shifted (e w : Nat) := decide (e*w/S ≠ Pricing.up (e*w) S)

def mode (e w : Nat) : Recalc :=
  if e = 0 then .zero else if shifted e w then .shifted else .normal

def charge (e p t : Nat) := Pricing.down (e * (10000 * S + p)) (10000 * S) t

structure Frame (n : Nat) where
  method : Action
  actor : Fin n
  market : Config n
  listed : Bool
  row : Option (Account n)
  matchesMarket : Bool
  qty : Nat
  risk : Int
  threshold : Int
  penalty : Int
  configured : Bool
  rate : Nat
  stored : Bool
  found : Bool
  explicit : Bool

def Frame.approved (f : Frame n) := f.row.any fun x => f.stored || decide (0 < x.approval)

def base (c : Config n) (s : State n k) (a : Attempt n k)
    (configured stored explicit : Bool) (method : Action) : Frame n :=
  ⟨method,a.actor,c,true,s.account a.id,a.matchesMarket,0,0,0,0,
   configured,s.penalty,stored,a.found,explicit⟩

def input (c : Config n) (s : State n k) (a : Attempt n k)
    (configured stored explicit : Bool) : Frame n :=
  let f := base c s a configured stored explicit
  match a.method with
  | .penalty q => {f .configure with penalty := q}
  | .account (.deposit q) => {f .deposit with qty := q}
  | .account (.withdraw q) => {f .withdraw with qty := q}
  | .account (.approve q) => {f .approve with qty := q}
  | .account (.lock q) => {f .lock with qty := q}
  | .account (.release q) => {f .release with qty := q}
  | .account .liquidate => f .liquidate

def register (f : Frame n) : Register :=
  if f.listed then .duplicate
  else if f.risk ≤ 0 then .lowWeight
  else if (10000*S : Nat) < f.risk then .highWeight
  else if f.threshold ≤ 0 then .lowThreshold
  else if (10000*S : Nat) < f.threshold then .highThreshold
  else .saved

def configure (f : Frame n) : Configure :=
  if !f.listed then .missing
  else if f.market.controller ≠ f.actor then .wrong
  else if f.penalty < 0 then .low
  else if (2000*S : Nat) < f.penalty then .high
  else .saved

def deposit (f : Frame n) : Deposit :=
  if !f.listed then .missing
  else if f.qty = 0 then .zero
  else match f.row with
  | none => if f.actor = f.market.vault then .self true else .opened
  | some x =>
    if x.owner ≠ f.actor then .wrong
    else if !f.matchesMarket then .other
    else if f.actor = f.market.vault then .self false
    else .added (mode x.exposure f.market.weight)

def withdraw (f : Frame n) : Withdraw :=
  match f.row with
  | none => .absent
  | some x =>
    if x.owner ≠ f.actor then .wrong
    else if f.qty = 0 then .zero
    else if x.collateral < f.qty then .short
    else .checked (mode x.exposure f.market.weight)
      (decide (recalc (x.collateral - f.qty) x.exposure f.market.weight ≥ f.market.threshold))

def approve (f : Frame n) : Approve :=
  match f.row with
  | none => .absent
  | some x =>
    if x.owner ≠ f.actor then .wrong
    else if !f.matchesMarket then .other
    else if f.qty < x.exposure then .short
    else .saved

def lock (f : Frame n) : Lock :=
  if !f.listed then .missing
  else if f.market.controller ≠ f.actor then .wrong
  else match f.row with
  | none => .absent
  | some x =>
    if !f.matchesMarket then .other
    else if f.qty = 0 then .zero
    else if x.approval < x.exposure + f.qty then .denied f.approved
    else .saved (shifted (x.exposure + f.qty) f.market.weight)

def release (f : Frame n) : Release :=
  if !f.listed then .missing
  else if f.market.controller ≠ f.actor then .wrong
  else match f.row with
  | none => .absent
  | some x =>
    if !f.matchesMarket then .other
    else if f.qty = 0 then .zero
    else if x.exposure < f.qty then .short
    else .saved (mode (x.exposure - f.qty) f.market.weight)

def liquidate (f : Frame n) : Liquidate :=
  match f.row with
  | none => .absent
  | some x =>
    if f.market.threshold ≤ x.healthBps then .healthy
    else if !f.found then .missing
    else .settled f.explicit f.configured
      (decide (charge x.exposure f.rate f.market.tick > x.collateral))
      (decide (0 < seize x.collateral x.exposure f.rate f.market.tick))

def select (f : Frame n) : Path :=
  match f.method with
  | .main => .main
  | .health => .health f.row.isSome
  | .approval => .approval f.approved
  | .market => .market f.listed
  | .penalty => .penalty f.configured
  | .register => .register (register f)
  | .configure => .configure (configure f)
  | .deposit => .deposit (deposit f)
  | .withdraw => .withdraw (withdraw f)
  | .approve => .approve (approve f)
  | .lock => .lock (lock f)
  | .release => .release (release f)
  | .liquidate => .liquidate (liquidate f)

theorem entry (f : Frame n) : (select f).action = f.method := by
  cases h : f.method <;> simp only [select,h] <;> rfl

end SoraSwap.CodeMarginSelect
