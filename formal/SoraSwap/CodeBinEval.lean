/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinTable
import SoraSwap.CodeRouteEval
import SoraSwap.RouteBinQuote

/-!
The fee guard runs on a signed integer. Only the subsequent quantity
arithmetic uses the nonnegative projection of the fee. Price and
direction also use their original signed arguments. Amounts and
reserves are quantities in scale-28 units. The two stable asset
lookups are independent of all other host observations.
-/
namespace SoraSwap.CodeBinEval
open CodeBinMachine (Program classify extract entry fee)
open CodeQuoteIR (Expr)
open CodeQuoteEval (Inputs Table eval put)
open CodeImage (File)
open RouteBinQuote (Query)

structure Arguments where
  reserveBase : Nat
  reserveQuote : Nat
  amount : Nat
  feePips : Int
  binId : Int
  binStep : Int
  inputIsBase : Int
  minBase : Nat
  minQuote : Nat
  cap : Nat
  deriving DecidableEq, Repr

structure Host where
  field : Nat → Nat
  definition : Nat → Option (Option (Fin 29))
  scratch : Table
  answer : CodeRouteEval.Answer

def Host.inputs (e : Host) : Inputs :=
  ⟨e.field,fun id => (e.definition id).isSome,
    fun id => (e.definition id).join.map Fin.val,e.scratch⟩

def query (e : Host) (a : Arguments) : Query :=
  ⟨a.reserveBase,a.reserveQuote,a.amount,a.feePips,a.binId,a.binStep,a.inputIsBase,
    a.minBase,a.minQuote,a.cap,e.definition (e.field 14),e.definition (e.field 15)⟩

def args (a : Arguments) :=
  [a.reserveBase,a.reserveQuote,a.amount,a.feePips.toNat,a.binId.toNat,a.binStep.toNat,
    a.inputIsBase.toNat,a.minBase,a.minQuote,a.cap]

def signed (rate : Int) : Expr → Option Int
  | .num n => some n
  | .arg 0 => some rate
  | _ => none

def compare (rate : Int) : Expr → Option Bool
  | .intLe x y => do return decide ((← signed rate x) ≤ (← signed rate y))
  | .lt x y => do return decide ((← signed rate x) < (← signed rate y))
  | _ => none

def validate (rate : Int) : Program → Option Nat
  | .done (.num n) => some n
  | .branch test yes no => do
    if ← compare rate test then validate rate yes else validate rate no
  | _ => none

def feeCall (file : File) (rate : Int) :=
  (extract file fee .invalid).bind (validate rate)

def assetCall (file : File) (e : Host) (pc id : Nat) :=
  (CodeRouteEval.run file e.inputs e.answer 1 pc 116 [id]).map CodeRouteEval.Receipt.result

abbrev Price := Int → Int → Option Nat

def execute (file : File) (price : Price) (e : Host) (a : Arguments) :
    Program → Table → Option Nat
  | .abort _,_ => none
  | .done v,t => some (eval e.inputs (args a) t v)
  | .branch cond yes no,t =>
    if eval e.inputs (args a) t cond ≠ 0 then execute file price e a yes t
    else execute file price e a no t
  | .invoke pc 116 arg next,t => do
    let result ← assetCall file e pc (eval e.inputs (args a) t arg)
    execute file price e a next (put t pc [result])
  | .invoke pc 77 (.arg 3) next,t => do
    let result ← feeCall file a.feePips
    execute file price e a next (put t pc [result])
  | .invoke ..,_ => none
  | .price next,t => do
    let result ← price a.binId a.binStep
    execute file price e a next (put t 815 [result])

def run (file : File) (price : Price) (e : Host) (a : Arguments) : Option Nat := do
  let code ← extract file entry (classify a.inputIsBase)
  execute file price e a code e.scratch

variable {file : File}

theorem feeChecked (ok : CodeBinTable.Verified file) (rate : Int) :
    feeCall file rate = if 0 ≤ rate ∧ rate < 1000000 then some 0 else none := by
  rw [feeCall,ok.guardAt]
  simp [CodeBinTable.guardFee,validate,compare,signed,CodeQuoteHelpers.ite_and]

theorem scaleChecked (ok : CodeRouteTable.Verified file) (e : Host) (pc id : Nat) :
    assetCall file e pc id = (e.definition id).map fun sc => (sc.getD 28).val := by
  rw [assetCall,CodeRouteEval.scale ok e.inputs e.answer 0 pc id]
  cases h : e.definition id with
  | none => simp [Host.inputs,h]
  | some sc => cases sc <;> simp [Host.inputs,h,CodeQuoteEval.scaleOf] <;> rfl

theorem extracted (ok : CodeBinTable.Verified file) (price : Price) (e : Host) (a : Arguments) :
    run file price e a = execute file price e a (CodeBinTable.program (classify a.inputIsBase))
      e.scratch := by
  rw [run,ok.programAt]
  rfl

end SoraSwap.CodeBinEval
