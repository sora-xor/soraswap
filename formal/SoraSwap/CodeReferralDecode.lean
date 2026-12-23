/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralGuards

/-! Parse each complete writer result independently of branch selection.
Counter effects keep the key, amount expression, and arithmetic operation.
Only a successful return carrying a unit can yield a proposal. -/
namespace SoraSwap.CodeReferralDecode
open CodeReferralMachine (Cell Event Path Result Shares)
open CodeReferralSpec (key fixed value portion residual paths spec exhaustive)
open CodeReferralSelect (Frame select)
open CodePolicy (Loaded)

inductive Edit where
  | bind (linked : Bool)
  | credit (direct parent : Option Cell)
  | claim
  deriving DecidableEq, Repr

abbrev Packet := Cell × Cell × Cell × Cell

structure Raw where
  edit : Edit
  transfer : Option Packet
  deriving DecidableEq, Repr

def writes (log : List Event) := log.filterMap fun e => match e with
  | .write k v => some (k,v)
  | _ => none

def packets (log : List Event) := log.filterMap fun e => match e with
  | .payment pc op args => some (pc,op,args)
  | _ => none

def additions (who : Cell) : Option Cell → List (Cell × Cell)
  | none => []
  | some q =>
    [(key 17 who,.encoded 18 (.addQ (value 17 who) q)),
     (key 19 who,.encoded 18 (.addQ (value 19 who) q))]

def changes : Edit → List (Cell × Cell)
  | .bind b =>
    [(key 20,.encoded 7 .authority)] ++
    (if b then [(key 10,.encoded 9 .parent)] else []) ++
    [(key 17,.encoded 18 (.lit 1)),(key 19,.encoded 18 (.lit 1)),
     (key 22,.encoded 18 (.lit 1)),(key 23,.encoded 12 (.lit 25))]
  | .claim =>
    [(key 17,.encoded 18 (.lit 1)),(key 22,.encoded 18 (.addQ (value 22) (value 17))),
     (key 23,.encoded 12 (.addI (value 23) (.lit 24)))]
  | .credit x y => additions .member x ++ additions (value 10) y

def reward (d : Bool) : Shares → Edit
  | .solo => .credit (some .qty) none
  | .split a b =>
    .credit (if a then some (portion d) else none) (if b then some (residual d) else none)

def splits (d : Bool) :=
  [reward d (.split true false),reward d (.split false true),reward d (.split true true)]

def patterns : List Edit :=
  [.bind false,.bind true,.claim,.credit (some .qty) none,.credit none none] ++
  splits false ++ splits true

def parse (r : Result) : Option Raw := do
  let .returned [.raw 0] := r.final | none
  let change ← patterns.find? (fun e => changes e == writes r.log)
  match packets r.log with
  | [] => return ⟨change,none⟩
  | [(1703,44,[a,b,c,q,.raw 0])] => return ⟨change,some (a,b,c,q)⟩
  | _ => none

def expected : Path → Option Raw
  | .bind false => some ⟨.bind false,none⟩
  | .parent .valid => some ⟨.bind true,none⟩
  | .claim .paid => some ⟨.claim,some (fixed 6,.authority,fixed 3,value 17)⟩
  | .accrue (.paid d shares) => some ⟨reward d shares,some (.authority,fixed 6,fixed 3,.qty)⟩
  | _ => none

set_option maxRecDepth 32768 in
theorem inspected : paths.all (fun p => parse (spec p) == expected p) = true := by decide +kernel

theorem decoded (p : Path) : parse (spec p) = expected p :=
  eq_of_beq (List.all_eq_true.mp inspected p (exhaustive p))

variable {n m : Nat}

def inspect (file : CodeImage.File) (f : Frame n m) :=
  CodeReferralMachine.invoke (CodeReferralBlocks.load file) f.method (CodeReferralGuards.reply f)

theorem actual {x : Loaded} (ok : CodeReferralImage.Checked x) (f : Frame n m) :
    inspect x.file f = some (spec (select f)) :=
  CodeReferralGuards.actual ok f

end SoraSwap.CodeReferralDecode
