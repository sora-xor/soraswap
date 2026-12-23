/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralSpec
import SoraSwap.CodeReferralHistory

/-! Separate the deployment arguments, the identity of the authenticated
actor, the requested names and the recorded referral relationship.
Definition availability is a host reply on accrual. -/
namespace SoraSwap.CodeReferralSelect
open CodeReferralBlocks (Action)
open CodeReferralMachine (Path Link Accrual Shares Init Claim)
open ReferralExecution (Config Book Member)
open CodeReferralHistory (Attempt)

variable {n m : Nat}

def unit (digits : Option Nat) := 10 ^ (28 - digits.getD 28)

def aligned (digits : Option Nat) (amount : Nat) :=
  amount / unit digits * unit digits = amount

instance (d : Option Nat) (q : Nat) : Decidable (aligned d q) := by
  unfold aligned; infer_instance

structure Frame (n m : Nat) where
  method : Action
  actor : Fin n
  member : Fin m
  parent : Fin m
  qty : Nat
  found : Bool
  digits : Option Nat
  config : Config n
  book : Book n m
  directArg : Int
  parentArg : Int

def base (digits : Option Nat) (c : Config n) (b : Book n m) (actor : Fin n)
    (i : Fin m) (a : Action) : Frame n m :=
  ⟨a,actor,i,i,0,false,digits,c,b,c.direct,c.parent⟩

def input (digits : Option Nat) (c : Config n) (b : Book n m) (a : Attempt n m) : Frame n m :=
  let make := base digits c b a.actor a.member
  match a.call with
  | .bind none => make .bind
  | .bind (some parent) => {make .parent with parent}
  | .claim => make .claim
  | .accrue qty found => {make .accrue with qty,found}

def Frame.row (f : Frame n m) := f.book f.member

def Frame.portion (f : Frame n m) :=
  Pricing.down (f.qty * f.config.direct) 10000 (unit f.digits)

def Frame.left (f : Frame n m) := f.qty - f.portion

def setup (f : Frame n m) : Init :=
  if f.config.threshold = 0 then .zero
  else if f.directArg < 0 then .directLow
  else if 10000 < f.directArg then .directHigh
  else if f.parentArg < 0 then .parentLow
  else if 10000 < f.parentArg then .parentHigh
  else if f.directArg + f.parentArg ≠ 10000 then .total
  else .valid

def link (f : Frame n m) : Link :=
  if f.member = f.parent then .same
  else if !(f.book f.parent).owner.isSome then .absent
  else if f.row.owner.isSome then .duplicate
  else .valid

def shares (f : Frame n m) : Shares :=
  if f.row.parent.isSome then .split (decide (0 < f.portion)) (decide (0 < f.left))
  else .solo

def accrual (f : Frame n m) : Accrual :=
  let d := f.digits.isSome
  if !f.row.owner.isSome then .absent
  else if f.qty = 0 then .zero
  else if !f.found then .missing
  else if ¬aligned f.digits f.qty then .bad d
  else if f.actor = f.config.treasury then .self d
  else .paid d (shares f)

def claim (f : Frame n m) : Claim :=
  match f.row.owner with
  | none => .absent
  | some a =>
    if a ≠ f.actor then .wrong
    else if f.row.pending = 0 then .zero
    else if f.row.pending < f.config.threshold then .below
    else if f.actor = f.config.treasury then .self
    else .paid

def select (f : Frame n m) : Path :=
  match f.method with
  | .init => .init (setup f)
  | .bind => .bind f.row.owner.isSome
  | .parent => .parent (link f)
  | .accrue => .accrue (accrual f)
  | .claim => .claim (claim f)
  | .mirror => .mirror f.row.owner.isSome f.row.parent.isSome
  | .config => .config
  | .main => .main

theorem entry (f : Frame n m) : (select f).action = f.method := by
  cases h : f.method <;> simp only [select,h] <;> rfl

end SoraSwap.CodeReferralSelect
