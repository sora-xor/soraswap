/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentSpec

/-! Accept only a returned mutation. Match every write by key,
schema and symbolic value and parse all payment packets in order. -/
namespace SoraSwap.CodeIntentDecode
open CodeIntentMachine (Cell Event Result Path Leg Delivery)
open CodeIntentSpec (key spec paths exhaustive fee net)

inductive Change where
  | opened | cancelled | filled (explicit : Bool)
  deriving Repr, DecidableEq

abbrev Transfer := Cell × Cell × Cell × Cell

structure Raw where
  change : Change
  transfers : List Transfer
  deriving Repr, DecidableEq

def packets (log : List Event) := log.filterMap fun e => match e with
  | .payment pc op args => some (pc,op,args)
  | _ => none

def writes (log : List Event) := log.filterMap fun e => match e with
  | .write k v => some (k,v)
  | _ => none

def edit : Change → List (Cell × Cell)
  | .opened =>
    [(key 10,.encoded 16 .authority),(key 2,.encoded 14 .input),(key 4,.encoded 14 .output),
     (key 5,.encoded 13 .qty),(key 6,.encoded 13 .minimum),(key 7,.encoded 11 .bps),
     (key 8,.encoded 11 .deadline),(key 42,.encoded 11 .nonce),(key 9,.encoded 11 (.lit 12)),
     (key 38,.encoded 13 (.lit 20)),(key 39,.encoded 13 (.lit 20)),(key 40,.encoded 11 (.lit 19))]
  | .cancelled => [(key 9,.encoded 11 (.lit 18))]
  | .filled d =>
    [(key 9,.encoded 11 (.lit 36)),(key 37,.encoded 16 .authority),
     (key 38,.encoded 13 .amountOut),(key 39,.encoded 13 (fee d)),(key 40,.encoded 11 .slot)]

def changes : List Change := [.opened,.cancelled,.filled false,.filled true]

def unpack : Nat × Nat × List Cell → Option Transfer
  | (1768,44,[a,b,c,q,.raw 0]) => some (a,b,c,q)
  | _ => none

def parse (r : Result) : Option Raw := do
  let .returned [.raw 0] := r.final | none
  let change ← changes.find? (fun m => writes r.log == edit m)
  return ⟨change,← (packets r.log).mapM unpack⟩

def settlement (d : Bool) (v : Delivery) (n : Bool) (l : Leg) : List Transfer :=
  (if v = .paid then [(.authority,.field 10,.field 4,.amountOut)] else []) ++
  (if n then [(.field 15,.authority,.field 2,net d)] else []) ++
  (if l = .paid then [(.field 15,.field 35,.field 2,fee d)] else [])

def expected : Path → Option Raw
  | .create (.deposit _ false) => some ⟨.opened,[(.authority,.field 15,.input,.qty)]⟩
  | .cancel (.transfer .zero) => some ⟨.cancelled,[]⟩
  | .cancel (.transfer .paid) =>
    some ⟨.cancelled,[(.field 15,.authority,.field 2,.field 5)]⟩
  | .fill (.settle d _ v n l) =>
    if l = .self then none else some ⟨.filled d,settlement d v n l⟩
  | _ => none

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem inspected : paths.all (fun p => parse (spec p) == expected p) = true := by decide +kernel

theorem decoded (p : Path) : parse (spec p) = expected p := by
  exact eq_of_beq (List.all_eq_true.mp inspected p (exhaustive p))

end SoraSwap.CodeIntentDecode
