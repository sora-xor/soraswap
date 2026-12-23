/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FarmArithmetic
import SoraSwap.FarmCalls

/-!
Source order for the five public mutations in farms/farm.ko. The only
host failures modeled here are ledger refusal and an unaligned top-up.
Assume authenticated entry, exact position lookup, representable arithmetic,
and a present reward definition giving the venue's immutable tick.
The transfer reads the opening ledger and the continuation runs on success.
Counters for deposits, withdrawals, resizes, grants and donors are ghost data.
-/
namespace SoraSwap.FarmProgram
open FarmCalls (Request Snapshot Site find)
open FarmCustody (Venue put)
open FarmJournal (Payment operation)
open Staking.Farm (Farm Position Index)
open FarmArithmetic (checkpoint carryShare slot)
open FarmLedger.Updates

variable {n : Nat}

inductive Failure where
  | positionMissing | stakerMismatch | slotRewind | invalidRewardAmount
  | invalidStakeAmount | insufficientStake | noReward | selfTransfer | denied
  deriving DecidableEq

inductive Outcome (n : Nat) where
  | failed (why : Failure)
  | accepted (state : Snapshot n) (result : Option Nat)

def report : Outcome n → Option (Snapshot n × Option Nat)
  | .failed _ => none
  | .accepted state result => some (state,result)

def transfer (v : Venue n) (s : Snapshot n) (y : Payment n) (result : Option Nat)
    (after : Unit → Snapshot n) : Outcome n :=
  if y.caller = v.treasury then .failed .selfTransfer
  else match Ledger.step y.auth s.ledger (operation v y) with
    | none => .failed .denied
    | some ledger =>
      .accepted {after () with ledger, payments := s.payments ++ [y]} result

def collectFunds (v : Venue n) (s : Snapshot n) (r : Request n) (f : Farm) (q : Nat) : Outcome n :=
  if v.tick ∣ q then
    transfer v s ⟨.fund,r.caller,q,r.auth⟩ (some q) fun _ =>
      {s with
        farm := {f with budget := fund f.budget q},
        totals := {s.totals with funded := s.totals.funded + q},
        funds := put s.funds r.caller q}
  else .failed .denied

def register (s : Snapshot n) (j : Index) : Site n :=
  ⟨[],⟨0,j.value,0,0,0⟩,s.positions⟩

def deposit (v : Venue n) (s : Snapshot n) (r : Request n) (f : Farm)
    (key : String) (q : Nat) (c : Site n) :=
  let (j,p) := checkpoint f.index s.totals.stake c.position
  transfer v s ⟨.stake,r.caller,q,r.auth⟩ none fun _ =>
    let next := addOwned p.stake q
    let row := {p with stake := next, carryDebt := carryShare j next}
    {s with
      farm := {f with index := j}, positions := c.write key r.caller row,
      totals := {s.totals with
        stake := addTotal s.totals.stake q,
        deposited := s.totals.deposited + q, resizes := s.totals.resizes + 1}}

def withdraw (v : Venue n) (s : Snapshot n) (r : Request n) (f : Farm)
    (key : String) (q : Nat) (c : Site n) : Outcome n :=
  let staked := c.position.stake
  if q > staked then .failed .insufficientStake
  else
    let (j,p) := checkpoint f.index s.totals.stake c.position
    transfer v s ⟨.unstake,r.caller,q,r.auth⟩ none fun _ =>
      let next := takeOwned staked q
      let row := {p with stake := next, carryDebt := carryShare j next}
      {s with
        farm := {f with index := j}, positions := c.write key r.caller row,
        totals := {s.totals with
          stake := takeTotal s.totals.stake q,
          returned := s.totals.returned + q, resizes := s.totals.resizes + 1}}

def harvest (v : Venue n) (s : Snapshot n) (r : Request n) (f : Farm)
    (key : String) (c : Site n) : Outcome n :=
  let (j,p) := checkpoint f.index s.totals.stake c.position
  let q := p.accrued / v.tick * v.tick
  if q = 0 then .failed .noReward
  else transfer v s ⟨.claim,r.caller,q,r.auth⟩ none fun _ =>
    let row := {p with accrued := remaining p.accrued q, claimed := collect p.claimed q, debt := j.value}
    {s with
      farm := {f with index := j}, positions := c.write key r.caller row,
      totals := {s.totals with distributed := distribute s.totals.distributed q}}

def advance (v : Venue n) (s : Snapshot n) (r : Request n) (cont : Farm → Nat → Outcome n) : Outcome n :=
  match slot s.farm r.height v.rate s.totals.stake with
  | none => .failed .slotRewind
  | some (f,amount) => cont f amount

def owned (s : Snapshot n) (r : Request n) (key : String) (cont : Site n → Outcome n) : Outcome n :=
  match find key s.positions with
  | none => .failed .positionMissing
  | some (owner,c) => if owner = r.caller then cont c else .failed .stakerMismatch

def invoke (v : Venue n) (s : Snapshot n) (r : Request n) : Outcome n :=
  match r.action with
  | .syncSlot => advance v s r fun f emitted => .accepted {s with farm := f} (some emitted)
  | .fundRewards q =>
    if q = 0 then .failed .invalidRewardAmount
    else advance v s r fun f _ => collectFunds v s r f q
  | .stake key q =>
    if q = 0 then .failed .invalidStakeAmount
    else advance v s r fun f _ =>
      match find key s.positions with
      | none => deposit v s r f key q (register s f.index)
      | some (owner,c) =>
        if owner = r.caller then deposit v s r f key q c else .failed .stakerMismatch
  | .unstake key q => owned s r key fun c =>
    if q = 0 then .failed .invalidStakeAmount
    else advance v s r fun f _ => withdraw v s r f key q c
  | .claim key => owned s r key fun c => advance v s r fun f _ => harvest v s r f key c

def commit (v : Venue n) (s : Snapshot n) (r : Request n) : Snapshot n :=
  match invoke v s r with
  | .failed _ => s
  | .accepted t _ => t

def run (v : Venue n) (s : Snapshot n) (rs : List (Request n)) :=
  rs.foldl (commit v) s

theorem rollback {v : Venue n} {s : Snapshot n} {r : Request n} {why : Failure}
    (rejected : invoke v s r = .failed why) (rest : List (Request n)) :
    commit v s r = s ∧ run v s (r :: rest) = run v s rest := by
  simp [commit,run,rejected]

end SoraSwap.FarmProgram
