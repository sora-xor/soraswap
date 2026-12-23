/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginSpec

/-! Decode a writer from the full list of typed writes, independently
extract its transfer arguments and read its return register. Aborts
discard even the writes staged before the last guard. -/
namespace SoraSwap.CodeMarginDecode
open CodeMarginMachine (Cell Event Result Path Recalc)
open CodeMarginSpec (key value m linked rating owed taken paths spec exhaustive)

inductive Edit where
  | register | configure | approve
  | deposit (fresh : Bool) (mode : Recalc)
  | withdraw (mode : Recalc)
  | lock (mode : Recalc)
  | release (mode : Recalc)
  | liquidate (amount : Cell)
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

def pair (i t : Nat) (v : Cell) (arg : Cell := .id) := (key i arg,Cell.encoded t v)

def fresh :=
  [pair 1 19 .authority,pair 15 0 .market,pair 3 4 (.lit 12),pair 5 4 (.lit 12),
    pair 6 7 (.lit 13),pair 8 9 (.lit 11)]

def changes : Edit → List (Cell × Cell)
  | .register =>
    [pair 20 19 .authority .market,pair 33 34 .asset .market,pair 23 19 .vault .market,
     pair 39 7 .weight .market,pair 32 7 .threshold .market]
  | .configure => [pair 37 7 .penalty .market]
  | .approve => [pair 18 4 .qty]
  | .deposit new c => (if new then fresh else []) ++
      [pair 3 4 (.addQ (value 3) .qty),pair 6 7 (rating c)]
  | .withdraw c => [pair 3 4 (.subQ (value 3) .qty),pair 6 7 (rating c)]
  | .lock c => [pair 5 4 (.addQ (value 5) .qty),pair 6 7 (rating c)]
  | .release c => [pair 5 4 (.subQ (value 5) .qty),pair 6 7 (rating c)]
  | .liquidate q =>
    [pair 3 4 (.subQ (value 3) q),pair 5 4 (.lit 12),pair 6 7 (.lit 13),
      pair 8 9 (.addI (value 8) (.lit 2))]

def patterns : List Edit :=
  [.register,.configure,.approve,.deposit true .zero,.liquidate (value 3)] ++
  [Recalc.zero,.normal,.shifted].flatMap (fun c =>
    [Edit.deposit false c,.withdraw c,.lock c,.release c]) ++
  [false,true].flatMap fun e => [Edit.liquidate (owed e false),.liquidate (owed e true)]

def parse (r : Result) : Option Raw := do
  let .returned [v] := r.final | none
  let edit ← patterns.find? (fun e => changes e == writes r.log)
  match packets r.log with
  | [] => return ⟨edit,none,v⟩
  | [(2182,44,[a,b,c,q,.raw 0])] => return ⟨edit,some (a,b,c,q),v⟩
  | _ => none

def plain (e : Edit) : Option Raw := some ⟨e,none,.raw 0⟩

def funding (new : Bool) (c : Recalc) : Option Raw :=
  some ⟨.deposit new c,some (.authority,m 23,m 33,.qty),.raw 0⟩

def expected : Path → Option Raw
  | .register .saved => plain .register
  | .configure .saved => plain .configure
  | .approve .saved => plain .approve
  | .deposit .opened => funding true .zero
  | .deposit (.added c) => funding false c
  | .withdraw (.checked c true) => some ⟨.withdraw c,some (linked 23,.authority,linked 33,.qty),.raw 0⟩
  | .lock (.saved shift) => plain (.lock (if shift then .shifted else .normal))
  | .release (.saved c) => plain (.release c)
  | .liquidate (.settled e c b p) =>
    let q := taken e c b
    some ⟨.liquidate q,if p then some (linked 23,linked 20,linked 33,q) else none,q⟩
  | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem inspected : paths.all (fun p => parse (spec p) == expected p) = true := by decide +kernel

theorem decoded (p : Path) : parse (spec p) = expected p :=
  eq_of_beq (List.all_eq_true.mp inspected p (exhaustive p))

end SoraSwap.CodeMarginDecode
