/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeQuoteTerms

/-!
Refinement of the extracted private calls and all three exported
quote views. Equality of Options observes rejection as well as values.
-/
namespace SoraSwap.CodeQuoteViews
open CodeQuoteEval
open CodeQuoteTable (Verified program)
open CodeQuoteHelpers (ite_and)
open CodeQuoteTerms (issuance redemption)
open CodeImage (File)
open N3xExecution.Projection
open N3x (fee gross)

variable {n : Nat} {file : File} {c : Config n} {sc : Nat → Option Nat}

def deposit (c : Config n) (x y z amount : Nat) :=
  [amount,fee x c.mintBps c.hub.ticks.a,fee y c.mintBps c.hub.ticks.b,fee z c.mintBps c.hub.ticks.c]

def charges (c : Config n) (s : Book) (q : Nat) (l : N3x.Leg) (t : Nat) :=
  fee (gross l q s.basket.total t) c.redeemBps t

def burn (c : Config n) (s : Book) (q : Nat) (p : Nat × Nat × Nat) :=
  [p.1,p.2.1,p.2.2,charges c s q s.basket.a c.hub.ticks.a,
    charges c s q s.basket.b c.hub.ticks.b,charges c s q s.basket.c c.hub.ticks.c]

theorem flag_one (b : Bool) : (flag b = 1) = (b = true) := by cases b <;> decide

theorem burnTerms (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d q : Nat) :
    run file (context c ctx s sc t) (d+3) 2821 [q] = (quoteAssets c ctx s q).map (burn c s q) := by
  rw [redemption ok]
  simp +instances [context,unitOf,scaleOf,precision.a,precision.b,precision.third,precision.token,
    flag_one,quoteAssets,scales,apply_ite (Option.map _),and_assoc,and_left_comm,and_comm,
    CodeQuoteTerms.outputs,CodeQuoteTerms.chargeOut,CodeQuoteTerms.payout,CodeQuoteTerms.gross]
  rfl

theorem balance (precision : Scales c sc) (ctx : Context n) (s : Book) (t : Table)
    (x y z : Nat) :
    let e := context c ctx s sc t
    CodeQuoteTerms.inside e (CodeQuoteTerms.net e x 24) (CodeQuoteTerms.net e y 25)
        (CodeQuoteTerms.net e z 26) = onTarget c s x y z := by
  simp only [CodeQuoteTerms.inside,CodeQuoteTerms.net,CodeQuoteTerms.tax,context,unitOf,scaleOf,
    precision.a,precision.b,precision.third]
  rfl

theorem mintTerms (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d x y z : Nat) :
    run file (context c ctx s sc t) (d+3) 2038 [x,y,z] =
      (quoteMint c ctx s x y z).map (deposit c x y z) := by
  rw [issuance ok,balance precision]
  simp +instances [context,unitOf,scaleOf,precision.a,precision.b,precision.third,precision.token,
    flag_one,quoteMint,scales,apply_ite (Option.map _),and_assoc,and_left_comm,and_comm,
    CodeQuoteTerms.minted,CodeQuoteTerms.proceeds,CodeQuoteTerms.tax,CodeQuoteTerms.net,
    deposit,minted,N3x.netIn,N3x.weight,N3x.contribution,Nat.add_assoc]

theorem mintView (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d x y z : Nat) :
    run file (context c ctx s sc t) (d+4) 2664 [x,y,z] =
      (quoteMint c ctx s x y z).map fun m => [m] := by
  rw [unfoldRun (count := 3) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.quoteMint,CodeQuoteEval.execute,eval,mintTerms ok precision]
  cases quoteMint c ctx s x y z <;> rfl

theorem assetsView (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d q : Nat) :
    run file (context c ctx s sc t) (d+4) 2724 [q] =
      (quoteAssets c ctx s q).map fun p => [p.1,p.2.1,p.2.2] := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.quoteAssets,CodeQuoteEval.execute,eval,burnTerms ok precision]
  cases quoteAssets c ctx s q <;> rfl

theorem redeemView (ok : Verified file) (precision : Scales c sc) (ctx : Context n)
    (s : Book) (t : Table) (d q : Nat) :
    run file (context c ctx s sc t) (d+4) 2690 [q] =
      (quoteRedeem c ctx s q).map fun a => [a] := by
  rw [unfoldRun (count := 1) ok _ (by decide) rfl]
  simp [program,CodeQuoteTable.quoteRedeem,CodeQuoteTable.sum,CodeQuoteEval.execute,eval,
    burnTerms ok precision,quoteRedeem]
  cases quoteAssets c ctx s q <;> rfl

end SoraSwap.CodeQuoteViews
