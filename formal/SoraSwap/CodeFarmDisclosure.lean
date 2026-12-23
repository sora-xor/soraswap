/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFarmOutput

/-! Host input publications are distinct from public return values.
Keep every publication in order, including comparisons on aborting
paths. An observer of the host inputs can see the stored owner. -/
namespace SoraSwap.CodeFarmDisclosure
open CodeFarmMachine (Cell Event Path Result)
open CodeFarmQuestions (paths exhaustive)
open CodeFarmSpec (atKey global subI delta emission rounded increment spec)
open CodeFarmGuards (inspect actual)
open CodeFarmSelect (Input select)
open CodePolicy (Loaded)
open FarmCalls (Snapshot)
open FarmCustody (Venue)
open FarmJournal (Payment)

def published (r : Result) := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def expected : Path → List Cell
  | .owner none | .advance .rewind | .fund false | .stake none | .unstake none
  | .unstake (some false) | .debt none => [.lit 21]
  | .owner (some b) => [atKey 20,.staker] ++ if b then [] else [.lit 21]
  | .claim (some (_,true)) => [global 26]
  | .claim _ => [global 26,.lit 21]
  | .move (some true) => [.src,.dst,.lit 21]
  | .move (some false) => [.src,.dst,.src,.dst,.asset,.qty,.raw 0]
  | .checked b => [.amount] ++ if b then [] else [.lit 21]
  | .carry (some true) => [.qty,global 17]
  | .advance (.emit cap active) =>
    let q := emission cap
    [global 35,subI .height (global 36)] ++
      if active then [q,.lit 11,global 15,rounded q,increment q,global 15] else []
  | .accrue _ (.simple true) => [delta,.lit 11]
  | .accrue _ (.fractional _ earned _) => [atKey 1,delta] ++ if earned then [.lit 11] else []
  | _ => []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem classified : paths.all (fun p => published (spec p) == expected p) = true := by
  decide +kernel

variable {x : Loaded} {n : Nat}

def observe (file : CodeImage.File) (f : Input) := (inspect file f).map published

theorem ordered (h : CodeFarmImage.Checked x) (f : Input) :
    observe x.file f = some (expected (select f)) := by
  have cert := List.all_eq_true.mp classified _ (exhaustive (select f))
  rw [observe,actual h,Option.map_some,eq_of_beq cert]

def ownerInput (s : Snapshot n) (key : String) (actor : Fin n) : Input :=
  {method := .owner, owner := (FarmCalls.find key s.positions).map fun row => decide (actor = row.1)}

inductive Word (n : Nat) where
  | account (actor : Fin n)
  | errorTable
  | asset (id : Nat)
  | quantity (q : Nat)
  | scope (id : Nat)
  deriving DecidableEq, Repr

def account (s : Snapshot n) (key : String) (actor : Fin n) : Cell → Option (Word n)
  | .field (.key 20 (.encoded 0 .id)) =>
    (FarmCalls.find key s.positions).map fun row => .account row.1
  | .staker => some (.account actor)
  | .lit 21 => some .errorTable
  | _ => none

def comparison (file : CodeImage.File) (s : Snapshot n) (key : String) (actor : Fin n) := do
  let words ← observe file (ownerInput s key actor)
  words.mapM (account s key actor)

theorem owner (h : CodeFarmImage.Checked x) (s : Snapshot n) (key : String) (actor : Fin n) :
    comparison x.file s key actor = some (match FarmCalls.find key s.positions with
      | none => [.errorTable]
      | some (who,_) => [.account who,.account actor] ++ if actor = who then [] else [.errorTable]) := by
  rw [comparison,ordered h]
  cases row : FarmCalls.find key s.positions with
  | none => simp [ownerInput,row,select,expected,account]
  | some pair =>
    obtain ⟨who,c⟩ := pair
    by_cases eq : actor = who <;> simp [ownerInput,row,select,expected,atKey,CodeFarmSpec.key,account,eq]

theorem distinguish {s t : Snapshot n} {key : String} {actor a b : Fin n} {c d : FarmCalls.Site n}
    (h : CodeFarmImage.Checked x) (left : FarmCalls.find key s.positions = some (a,c))
    (right : FarmCalls.find key t.positions = some (b,d)) (different : a ≠ b) :
    comparison x.file s key actor ≠ comparison x.file t key actor := by
  rw [owner h,owner h,left,right]
  simp [different]

def moveInput (v : Venue n) (y : Payment n) : Input :=
  let (a,b,_) := CodeFarmPayment.ends v y
  {method := .move, qty := y.amount, self := decide (b = a)}

def argument (v : Venue n) (y : Payment n) (c : Cell) : Option (Word n) :=
  let (a,b,asset) := CodeFarmPayment.ends v y
  match c with
  | .src => some (.account a)
  | .dst => some (.account b)
  | .asset => some (.asset asset)
  | .qty => some (.quantity y.amount)
  | .raw 0 => some (.scope 0)
  | .lit 21 => some .errorTable
  | _ => none

def candidate (file : CodeImage.File) (v : Venue n) (y : Payment n) := do
  let words ← observe file (moveInput v y)
  words.mapM (argument v y)

theorem move (h : CodeFarmImage.Checked x) (v : Venue n) (y : Payment n) :
    candidate x.file v y = some (
      let (a,b,asset) := CodeFarmPayment.ends v y
      if y.amount = 0 then []
      else if b = a then [.account a,.account b,.errorTable]
      else [.account a,.account b,.account a,.account b,.asset asset,.quantity y.amount,.scope 0]) := by
  rw [candidate,ordered h]
  unfold moveInput argument
  obtain ⟨a,b,asset,eq⟩ : ∃ a b asset, CodeFarmPayment.ends v y = (a,b,asset) :=
    ⟨_,_,_,rfl⟩
  by_cases zero : y.amount = 0 <;> by_cases self : b = a <;> simp [eq,select,expected,zero,self]

end SoraSwap.CodeFarmDisclosure
