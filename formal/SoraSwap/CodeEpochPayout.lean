/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochAfter
import SoraSwap.CodeEpochIndex
import SoraSwap.CodeEpochRefund

/-!
Read the actual amount operand of each move in the fill continuation.
All values in Prices count 10⁻²⁸ ledger units. The input to the pricing
function counts base-asset ticks, as in the archived order book.
-/
namespace SoraSwap.CodeEpochPayout
open CodeEpochMachine (Cell Event Host invoke)
open CodeEpochBlocks (load Program)
open CodeC10Policy (Loaded)
open CodeEpochOrder (Agrees scalar assetIndex present amountLog)
open CodeEpochAfter (resume replies result)
open CodeEpochFill (baseOut quote refund)
open CodeEpochBind (movements account coin)
open CodeEpochSigned (lines Line)
open CodeEpochRefund (amount proceeds)
open AuctionSettlement (Epoch Slot Receipt)
open AuctionSettlement.Projection (unit total capacity prior portion cost receipt fill skipped leg)
open AuctionPosted (Manager)
open Ledger (Op)

structure Prices where
  deposit : Nat
  baseBefore : Nat
  baseAfter : Nat
  quoteBefore : Nat
  quoteAfter : Nat

def model (e : Epoch) (o : Slot) (pre : Nat) : Prices :=
  let b := portion e (total e o) pre
  let a := portion e (total e o) (pre + capacity e o)
  ⟨amount e o,b * unit e.baseScale,a * unit e.baseScale,
    cost e b * unit e.quoteScale,cost e a * unit e.quoteScale⟩

def funds (p : Prices) (bid : Bool) :=
  decide (p.deposit ≥ if bid then p.quoteAfter - p.quoteBefore else p.baseAfter - p.baseBefore)

def read (p : Prices) : Cell → Option Nat
  | .out 3961 => some p.deposit
  | .out 4676 => some p.baseBefore
  | .out 4705 => some p.baseAfter
  | .out 4724 => some p.quoteAfter
  | .out 4735 => some p.quoteBefore
  | .binary 0x10144 a b => do return (← read p a) - (← read p b)
  | _ => none

def legs (bid : Bool) : List Event :=
  [.call (if bid then 4189 else 4960) .move
     [scalar 28,.authority,scalar (assetIndex (!bid)),if bid then baseOut else quote],
   .call (if bid then 4213 else 4984) .move
     [scalar 28,.authority,scalar (assetIndex bid),refund bid]]

def out (e : Epoch) (o : Slot) (y : Receipt) :=
  if o.bid then y.baseOut * unit e.baseScale else y.quoteOut * unit e.quoteScale

def change (e : Epoch) (o : Slot) (y : Receipt) :=
  if o.bid then y.quoteRefund * unit e.quoteScale else y.baseRefund * unit e.baseScale

variable {n : Nat} {x : Loaded} {c : Manager n} {user : Fin n} {e : Epoch} {o : Slot}
  {pre : List Slot} {main readHost first second : Host}

def pay (body : Program) (c : Manager n) (user : Fin n) (p : Prices) (h : Host) :
    Event → Option (List (Op n))
  | .call _ .move [payer,payee,token,q] => do
    CodeEpochMove.inspect body h (← account c user payer) (← account c user payee)
      (← coin c token) (← read p q)
  | _ => none

def execute (body : Program) (c : Manager n) (user : Fin n) (p : Prices)
    (main readHost first second : Host) : Option (List (Op n)) := do
  let r ← resume body main
  let .returned [_] := r.final | none
  let amountRead ← invoke body .amount readHost
  guard (amountRead = amountLog)
  let [a,b] := movements r | none
  return (← pay body c user p first a) ++ (← pay body c user p second b)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem selected (bid : Bool) :
    movements (result bid true) = legs bid ∧ movements (result bid false) = [] := by
  cases bid <;> decide +kernel

theorem funded (active : skipped e o = false) (bound : AuctionSettlement.Bounded e) :
    funds (model e o (prior e o.bid pre)) o.bid = true ∧ 0 < total e o := by
  have fit := AuctionSettlement.affordable e o pre bound
  simp only [AuctionSettlement.Projection.affordableCheck,decide_eq_true_eq,active,
    Bool.false_eq_true,false_or] at fit
  refine ⟨?_,fit.1⟩
  have amountOk := fit.2
  cases side : o.bid
  all_goals
    simp only [fill,active,side,Bool.false_eq_true,↓reduceIte] at amountOk
    simp only [funds,model,amount,side,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      ← Nat.sub_mul]
    exact Nat.mul_le_mul_right _ amountOk

theorem values (active : skipped e o = false) :
    let p := model e o (prior e o.bid pre)
    let y := receipt o (fill e o pre)
    read p (if o.bid then baseOut else quote) = some (out e o y) ∧
    read p (refund o.bid) = some (change e o y) := by
  cases side : o.bid <;>
    simp [read,model,amount,fill,active,receipt,side,out,change,refund,CodeEpochFill.required,
      quote,baseOut,CodeEpochFill.sub,Nat.sub_mul]

theorem recorded (y : Receipt) :
    (lines c e o y).map (Line.op c.pool.vault user) =
      leg c.pool.vault user (proceeds c o) (out e o y) ++
      leg c.pool.vault user (CodeEpochRefund.refund c o) (change e o y) := by
  cases side : o.bid <;>
    simp [lines,CodeEpochSigned.legs,leg,proceeds,CodeEpochRefund.refund,out,change,side]
  all_goals split <;> split <;> rfl

theorem paid (ok : CodeEpochImage.Checked x)
    (path : Agrees main (replies o.bid true) (result o.bid true))
    (stored : Agrees readHost present amountLog) (different : c.pool.vault ≠ user)
    (active : skipped e o = false)
    (one : CodeEpochMove.Answers first c.pool.vault user (out e o (receipt o (fill e o pre))))
    (two : CodeEpochMove.Answers second c.pool.vault user (change e o (receipt o (fill e o pre)))) :
    execute (load x.file) c user (model e o (prior e o.bid pre)) main readHost first second =
      some ((lines c e o (receipt o (fill e o pre))).map (Line.op c.pool.vault user)) := by
  have leg₁ := CodeEpochMove.checked ok.code one (proceeds c o)
  have leg₂ := CodeEpochMove.checked ok.code two (CodeEpochRefund.refund c o)
  rw [ite_eq_right (by simp [different])] at leg₁ leg₂
  obtain ⟨proceedsRead,refundRead⟩ := values (pre := pre) active
  rw [recorded,execute,CodeEpochAfter.actual ok _ _ path]
  have ret : (result o.bid true).final = .returned [if o.bid then baseOut else quote] := rfl
  simp only [Option.bind_eq_bind,Option.bind_some,ret,CodeEpochOrder.actual ok CodeEpochOrder.principal stored,
    guard,ite_true,(selected o.bid).1,legs,pay,account,proceedsRead,refundRead]
  cases side : o.bid
  all_goals
    simp only [side,coin,scalar,assetIndex,proceeds,CodeEpochRefund.refund,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,↓reduceIte,Option.bind_some,Option.pure_def] at *
    simp [leg₁,leg₂]

end SoraSwap.CodeEpochPayout
