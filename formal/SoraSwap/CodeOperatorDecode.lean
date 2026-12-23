/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorSpec

/-! Read the return registers, the entire list of writes and every
payment independently. A unit with no effect is not a writer result.
The staged clear on an aborted withdrawal never yields a proposal. -/
namespace SoraSwap.CodeOperatorDecode
open CodeOperatorMachine (Cell Event Result Path)
open CodeOperatorSpec (key value paths spec exhaustive)

inductive Edit where
  | register | delay | accrue | claim | withdraw
  | bond (clear : Bool)
  | heartbeat (jailed : Bool)
  | request (prior configured jailed : Bool)
  deriving DecidableEq, Repr

abbrev Packet := Cell × Cell × Cell × Cell

structure Raw where
  edit : Edit
  transfer : Option Packet
  returned : Cell
  deriving DecidableEq, Repr

def writes (log : List Event) := log.filterMap fun e => match e with
  | .write k v => some (k,v)
  | _ => none

def packets (log : List Event) := log.filterMap fun e => match e with
  | .payment pc op args => some (pc,op,args)
  | _ => none

def bit (b : Bool) : Cell := if b then .lit 24 else .lit 18

def pair (i t : Nat) (v : Cell) := (key i,Cell.encoded t v)

def changes : Edit → List (Cell × Cell)
  | .delay => [pair 34 19 .delay]
  | .register =>
    [pair 12 7 .owner,pair 13 5 .bondAsset,pair 14 7 .bondVault,
     pair 4 5 .feeAsset,pair 6 7 .feeVault,pair 16 10 .minimum,
     pair 15 10 (.lit 1),pair 20 21 (.lit 26),pair 25 19 (.lit 18),
     pair 9 10 (.lit 1),pair 17 19 (.lit 24)]
  | .accrue => [pair 9 10 (.addQ (value 9) .qty)]
  | .claim => [pair 9 10 (.lit 1)]
  | .withdraw => [pair 29 10 (.lit 1)]
  | .bond clear => [pair 15 10 (.addQ (value 15) .qty)] ++
      (if clear then [pair 17 19 (.lit 18)] else [])
  | .heartbeat jail => [pair 25 19 .slot,pair 20 21 .health,pair 17 19 (bit jail)]
  | .request prior configured jail =>
    let pending := if prior then value 29 else .lit 1
    let slots := if configured then value 34 else .lit 37
    [pair 15 10 (.subQ (value 15) .qty),pair 29 10 (.addQ pending .qty),
     pair 31 19 (.addI .now slots)] ++ (if jail then [pair 17 19 (.lit 24)] else [])

def patterns : List Edit :=
  [.register,.delay,.accrue,.claim,.withdraw,.bond false,.bond true,.heartbeat false,.heartbeat true] ++
  [false,true].flatMap fun p => [false,true].flatMap fun c =>
    [Edit.request p c false,Edit.request p c true]

def parse (r : Result) : Option Raw := do
  let .returned [v] := r.final | none
  let edit ← patterns.find? (fun e => changes e == writes r.log)
  match packets r.log with
  | [] => return ⟨edit,none,v⟩
  | [(1363,44,[a,b,c,q,.raw 0])] => return ⟨edit,some (a,b,c,q),v⟩
  | _ => none

def plain (e : Edit) : Option Raw := some ⟨e,none,.raw 0⟩

def deposit (e : Edit) (coin vault : Nat) : Option Raw :=
  some ⟨e,some (.authority,value vault,value coin,.qty),.raw 0⟩

def release (e : Edit) (coin vault amount : Nat) : Option Raw :=
  some ⟨e,some (value vault,.authority,value coin,value amount),value amount⟩

def expected : Path → Option Raw
  | .register .saved => plain .register
  | .delay .saved => plain .delay
  | .bond .small | .bond .sick => deposit (.bond false) 13 14
  | .bond .active => deposit (.bond true) 13 14
  | .accrue .paid => deposit .accrue 4 6
  | .claim .paid => release .claim 4 6 9
  | .withdraw .paid => release .withdraw 13 14 29
  | .heartbeat .active => plain (.heartbeat false)
  | .heartbeat .jailed => plain (.heartbeat true)
  | .request (.saved _ p c j) => plain (.request p c j)
  | _ => none

set_option maxRecDepth 32768 in
theorem inspected : paths.all (fun p => parse (spec p) == expected p) = true := by decide +kernel

theorem decoded (p : Path) : parse (spec p) = expected p :=
  eq_of_beq (List.all_eq_true.mp inspected p (exhaustive p))

end SoraSwap.CodeOperatorDecode
