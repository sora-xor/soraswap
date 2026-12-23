/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketEval

namespace SoraSwap.CodeBasketSteps
open CodeBasketEval
open CodeBasketTable (Checked program read)
open CodePolicy (Loaded)
open CodeQuoteEval (Inputs Table Scales eval put context equal_test lt_test)
open CodeBasketMachine (actor)
open N3xExecution.Projection (Config Context Book Input)

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}

def frame (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat) (t : Table) :=
  extended (context c ctx s sc t) c ctx s

def call (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : Book) (sc : Nat → Option Nat)
    (t : Table) (d : Nat) :=
  dispatch file (context c ctx s sc t) (frame c ctx s sc t) d

theorem entry (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (k : Input n) :
    stage x.file c ctx s sc t d k =
      if ctx.assetOps then execute (frame c ctx s sc t) (arguments k)
        (call x.file c ctx s sc t d) (program (method k).pc) t else none := by
  have hit := ok.callers (method k).pc (by cases k <;> rfl)
  simp only [stage,hit,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem known (a : Fin n) : account a.val = some a := by simp [account,a.isLt]

theorem outside (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) (a : Fin n) :
    call x.file c ctx s sc t d 63 [a.val] =
      if a ≠ c.hub.vault then some [0] else none := by
  simp +instances [call,dispatch,ok.callers 63 (by decide),program,CodeBasketTable.externalAccount,
    guardCall,eval,frame,extended,CodeQuoteEval.equal,CodeQuoteEval.flag]
  simp [Fin.val_inj,eq_comm]

theorem owner (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) :
    call x.file c ctx s sc t d 100 [] = if ctx.actor = c.owner then some [0] else none := by
  simp +instances [call,dispatch,ok.callers 100 (by decide),program,CodeBasketTable.owner,
    guardCall,eval,frame,extended,equal_test,actor,Fin.val_inj]

theorem initialized (ok : Checked x) (c : Config n) (ctx : Context n) (s : Book)
    (sc : Nat → Option Nat) (t : Table) (d : Nat) :
    call x.file c ctx s sc t d 26 [] = if ctx.initialized then some [0] else none := by
  change CodeQuoteEval.run x.file (context c ctx s sc t) (d+2+1) 26 [] = _
  rw [CodeQuoteHelpers.initialized ok.calculation]
  simp +instances [context,CodeQuoteViews.flag_one]

theorem receive_if (p : Prop) [Decidable p] (count : Nat) (xs : List Nat)
    (next : List Nat → Option (Receipt n)) :
    receive count (if p then some xs else none) next =
      if p then receive count (some xs) next else none := by split <;> rfl

theorem receive_values (count : Nat) (xs : List Nat) (next : List Nat → Option (Receipt n))
    (valid : xs.length = count) : receive count (some xs) next = next xs := by
  simp [receive,valid]

theorem deposit (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (t : Table) (d a b z : Nat) :
    call x.file c ctx s sc t d 2038 [a,b,z] =
      (N3xExecution.Projection.quoteMint c ctx s a b z).map (CodeQuoteViews.deposit c a b z) :=
  CodeQuoteViews.mintTerms ok.calculation precision ctx s t d a b z

theorem burn (ok : Checked x) (precision : Scales c sc) (ctx : Context n) (s : Book)
    (t : Table) (d q : Nat) :
    call x.file c ctx s sc t d 2821 [q] =
      (N3xExecution.Projection.quoteAssets c ctx s q).map (CodeQuoteViews.burn c s q) :=
  CodeQuoteViews.burnTerms ok.calculation precision ctx s t d q

end SoraSwap.CodeBasketSteps
