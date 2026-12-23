/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmAccrue

/-! Resolve the move helper's scoped packet before admission. The slot
and position edits have not been committed when the ledger is consulted. -/
namespace SoraSwap.CodeFarmPayment
open CodeFarmSelect (Input select)
open CodeFarmDecode (decode decoded expected)
open CodePolicy (Loaded)
open FarmProgram (Outcome transfer)
open FarmJournal (Payment operation)
open FarmCustody (Venue)
open FarmCalls (Snapshot Request Site find)

variable {n : Nat} {x : Loaded}

/-- The asset and direction come from the four decoded move argument vectors. -/
def ends (v : Venue n) (y : Payment n) : Fin n × Fin n × Ledger.Asset :=
  match y.method with
  | .fund => (y.caller,v.treasury,v.reward)
  | .stake => (y.caller,v.treasury,v.principal)
  | .unstake => (v.treasury,y.caller,v.principal)
  | .claim => (v.treasury,y.caller,v.reward)

inductive Packet (n : Nat) where
  | skip | self | send (op : Ledger.Op n)

def move (file : CodeImage.File) (v : Venue n) (y : Payment n) : Option (Packet n) := do
  let (a,b,c) := ends v y
  let .move mode ← decode file {method := .move, qty := y.amount, self := decide (b = a)} | none
  match mode with
  | none => return .skip
  | some true => return .self
  | some false => return .send ⟨c,.transfer a b y.amount⟩

theorem packet (h : CodeFarmImage.Checked x) (v : Venue n) (y : Payment n) :
    move x.file v y =
      if y.amount = 0 then some .skip
      else if y.caller = v.treasury then some .self
      else some (.send (operation v y)) := by
  unfold move
  cases eq : y.method <;> by_cases zero : y.amount = 0 <;> by_cases self : y.caller = v.treasury <;>
    simp [decoded h,select,expected,ends,operation,eq,zero,self,eq_comm (a := v.treasury)]

def settle (file : CodeImage.File) (v : Venue n) (s : Snapshot n) (y : Payment n)
    (out : Option Nat) (write : Unit → Option (Snapshot n)) : Option (Outcome n) := do
  match ← move file v y with
  | .skip => none
  | .self => return .failed .selfTransfer
  | .send op =>
    match Ledger.step y.auth s.ledger op with
    | none => return .failed .denied
    | some ledger =>
      let next ← write ()
      return .accepted {next with ledger, payments := s.payments ++ [y]} out

theorem admitted (h : CodeFarmImage.Checked x) (v : Venue n) (s : Snapshot n) (y : Payment n)
    (out : Option Nat) (write : Unit → Option (Snapshot n)) (after : Unit → Snapshot n)
    (positive : y.amount ≠ 0) (staged : write () = some (after ())) :
    settle x.file v s y out write = some (transfer v s y out after) := by
  rw [settle,packet h,ite_eq_right positive,transfer]
  by_cases self : y.caller = v.treasury
  · simp [self]
  simp only [self,ite_false,Option.bind_eq_bind,Option.bind_some]
  cases Ledger.step y.auth s.ledger (operation v y) <;> simp [staged]

def owner (file : CodeImage.File) (s : Snapshot n) (r : Request n) (key : String)
    (cont : Site n → Option (Outcome n)) : Option (Outcome n) := do
  let row := find key s.positions
  let .owner b ← decode file {method := .owner, owner := row.map fun t => decide (r.caller = t.1)}
    | none
  match b with
  | none => return .failed .positionMissing
  | some false => return .failed .stakerMismatch
  | some true => cont (← row).2

theorem owned (h : CodeFarmImage.Checked x) (s : Snapshot n) (r : Request n) (key : String)
    (cont : Site n → Option (Outcome n)) :
    owner x.file s r key cont = match find key s.positions with
    | none => some (.failed .positionMissing)
    | some (a,c) => if a = r.caller then cont c else some (.failed .stakerMismatch) := by
  rw [owner,decoded h]
  cases hit : find key s.positions with
  | none => rfl
  | some row =>
    obtain ⟨a,c⟩ := row
    by_cases eq : a = r.caller
    · subst a; simp [select,expected]
    simp [select,expected,eq,Ne.symm eq]

end SoraSwap.CodeFarmPayment
