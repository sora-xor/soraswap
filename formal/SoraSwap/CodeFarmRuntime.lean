/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmClaim

/-! Schedule the frames in call order. A caller continuation can require
data from an earlier helper, including post-accrual balances. Stop at
the first failure. The outer option fails closed on host or decoding errors. -/
namespace SoraSwap.CodeFarmRuntime
open CodeFarmClaim (Host)
open CodeFarmDecode (decode)
open CodeFarmPayment (owner)
open FarmCustody (Venue)
open FarmCalls (Request Site Snapshot find)
open FarmProgram (Outcome)
open Staking.Farm (Farm)

variable {n : Nat}

def advance (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (cont : Farm → Nat → Option (Outcome n)) : Option (Outcome n) := do
  match ← CodeFarmSlot.run file g.emissionOK s.farm r.height v.rate s.totals.stake with
  | none => return .failed .slotRewind
  | some (f,q) => cont f q

def sync (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) : Option (Outcome n) := do
  let .sync ← decode file {method := .root .sync} | none
  advance file g v s r fun f q => some (.accepted {s with farm := f} (some q))

def fund (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (q : Nat) : Option (Outcome n) := do
  let .fund positive ← decode file {method := .root .fund, qty := q} | none
  if !positive then return .failed .invalidRewardAmount
  advance file g v s r fun f _ => CodeFarmResize.fund file v s r f q

def create (s : Snapshot n) (f : Farm) : Site n :=
  ⟨[],⟨0,f.index.value,0,0,0⟩,s.positions⟩

def stake (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (key : String) (q : Nat) : Option (Outcome n) := do
  let who := (find key s.positions).map fun item => decide (r.caller = item.1)
  let .stake choice ← decode file {method := .root .stake, qty := q, owner := who} | none
  match choice with
  | none => return .failed .invalidStakeAmount
  | some fresh =>
    advance file g v s r fun f _ =>
      if fresh then CodeFarmResize.resize file g.creditOK false true v s r f key q (create s f)
      else owner file s r key fun c =>
        CodeFarmResize.resize file g.creditOK (g.stored key) true v s r f key q c

def unstake (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (key : String) (q : Nat) : Option (Outcome n) :=
  owner file s r key fun c => do
    let .unstake choice ← decode file {method := .root .unstake, qty := q, position := c.position} | none
    match choice with
    | none => return .failed .invalidStakeAmount
    | some enough =>
      advance file g v s r fun f _ =>
        if enough then CodeFarmResize.resize file g.creditOK (g.stored key) false v s r f key q c
        else some (.failed .insufficientStake)

def claim (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) (key : String) : Option (Outcome n) :=
  owner file s r key fun c =>
    advance file g v s r fun f _ => CodeFarmClaim.harvest file g v s r f key c

def execute (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n)
    (r : Request n) : Option (Outcome n) :=
  match r.action with
  | .syncSlot => sync file g v s r
  | .fundRewards q => fund file g v s r q
  | .stake k q => stake file g v s r k q
  | .unstake k q => unstake file g v s r k q
  | .claim k => claim file g v s r k

def report (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n) (r : Request n) :=
  (execute file g v s r).bind FarmProgram.report

def commit (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n) (r : Request n) :=
  ((report file g v s r).map Prod.fst).getD s

def run (file : CodeImage.File) (g : Host) (v : Venue n) (s : Snapshot n) (rs : List (Request n)) :=
  rs.foldl (commit file g v) s

end SoraSwap.CodeFarmRuntime
