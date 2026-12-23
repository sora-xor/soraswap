/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolEval
import SoraSwap.CodeBinForward

/-!
The final debit block preserves the exact quantities and fill handle,
with no other actions, precisely for a positive permitted spend.
-/
namespace SoraSwap.CodePoolDebit
open CodeImage (File)
open CodeQuoteEval (Inputs eval lt_test equal_test le_test)
open CodePoolTable (Verified)
open CodePoolEval (debit execute test Receipt result Planner)
open CodeBinWalk (Trace)
open SwapExecution (Pool)

variable {f : File} {e : Inputs} {p : Pool}

def check (amount minimum : Nat) (full : Bool) (remaining paid : Nat) :=
  let used := amount - remaining
  if 0 < used ∧ (full = true → used = amount) ∧ minimum ≤ paid then some (used,paid)
  else none

def attach (handle : Nat) (pair : Nat × Nat) := (pair.1,pair.2,handle)

theorem exact (ok : Verified f) (e : Inputs) (amount minimum : Nat) (full base : Bool)
    (remaining paid handle : Nat) :
    debit f e amount minimum full base remaining paid handle =
      (check amount minimum full remaining paid).map (result ∘ attach handle) := by
  rw [debit,ok.finalBlock,Option.bind_some]
  cases full <;>
    simp [CodePoolFrame.expected,CodePoolFrame.payout,CodePoolFrame.used,
      execute,test,eval,lt_test,le_test,equal_test,check,attach,result]
  all_goals split <;> simp_all <;> split <;> simp_all

theorem accepted (ok : Verified f) (e : Inputs) (amount minimum : Nat) (full base : Bool)
    (remaining paid handle : Nat) (r : Receipt) :
    debit f e amount minimum full base remaining paid handle = some r ↔
      remaining < amount ∧ (full = true → remaining = 0) ∧ minimum ≤ paid ∧
      r = ⟨[amount - remaining,paid,handle],[]⟩ := by
  rw [CodePoolDebit.exact ok]
  unfold check
  dsimp only
  split
  · rename_i good
    rw [Option.map_some,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨by omega,fun h => by have := good.2.1 h; omega,good.2.2,rfl⟩
    · rintro ⟨_,_,_,rfl⟩
      rfl
  · rename_i bad
    constructor
    · intro h
      contradiction
    · rintro ⟨le,all,min,_⟩
      exact False.elim (bad ⟨by omega,fun h => by rw [all h,Nat.sub_zero],min⟩)

def unpack (r : Receipt) : Option (Nat × Nat × Nat) :=
  match r.values,r.actions with
  | [used,paid,handle],[] => some (used,paid,handle)
  | _,_ => none

def finish (f : File) (e : Inputs) (amount minimum : Nat) (full base : Bool)
    (handle : Trace → Nat) (t : Trace) :=
  (debit f e amount minimum full base t.plan.remaining t.plan.output (handle t)).bind unpack

theorem finished (ok : Verified f) (e : Inputs) (amount minimum : Nat) (full base : Bool)
    (handle : Trace → Nat) (t : Trace) :
    finish f e amount minimum full base handle t =
      (CodeBinForward.close amount minimum full t).map (attach (handle t)) := by
  rw [finish,CodePoolDebit.exact ok,CodeBinForward.closed]
  change ((check amount minimum full t.plan.remaining t.plan.output).map _).bind _ =
    (check amount minimum full t.plan.remaining t.plan.output).map _
  cases check amount minimum full t.plan.remaining t.plan.output <;> rfl

theorem commit (ok : Verified f) (e : Inputs) (amount minimum : Nat) (full : Bool)
    (handle : Trace → Nat) (t : Trace) (used paid : Nat)
    (trace : CodeBinForward.simulate p amount = some t) :
    finish f e amount minimum full p.cfg.baseInput handle t = some (used,paid,handle t) ↔
      CodeBinForward.run p amount minimum full = some (used,paid) := by
  rw [finished ok,CodeBinForward.run,trace,Option.bind_some]
  cases CodeBinForward.close amount minimum full t with
  | none => simp
  | some pair => cases pair; simp [attach]

theorem silent (ok : Verified f) (left right : Inputs) (amount minimum : Nat) (full base : Bool)
    (remaining paid handle : Nat) :
    debit f left amount minimum full base remaining paid handle =
      debit f right amount minimum full base remaining paid handle := by
  rw [CodePoolDebit.exact ok,CodePoolDebit.exact ok]

end SoraSwap.CodePoolDebit
