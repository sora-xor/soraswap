/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillPost
import SoraSwap.CodePoolBundle

/-!
Recover the pre-loop registers and the remaining interpreter fuel from
the direction program. At the exit, every covered stack write leaves
the same pair of payment calls in both branches of the continuation.
-/
namespace SoraSwap.CodeFillContinuation
open CodeImage (File)
open CodePoolMachine (Program trace resume extract)
open CodeQuoteIR (State Cells Expr)
open CodePoolABI (direction)
open CodePoolIsolation (after Allowed)
open CodeFillBlocks (gate Live)
open CodePoolTable (selectOutput settle)

def follow : Program → Option (Expr × Program)
  | .invoke _ _ _ rest => follow rest
  | .fills ptr rest => some (ptr,rest)
  | _ => none

def payments : Program :=
  .branch (.intEq (.arg 5) (.num 1)) (selectOutput 58) (selectOutput 60)

theorem reached {f : File} {fuel pc : Nat} {s : State} {p tail : Program} {ptr : Expr}
    (ran : trace f direction fuel pc s = some p) (has : follow p = some (ptr,tail)) :
    ∃ st left, gate f st = true ∧ CodePoolMachine.value (st.reg 6) = some ptr ∧
      (resume st).bind (trace f direction left 6881) = some tail := by
  induction fuel generalizing pc s p with
  | zero => contradiction
  | succ fuel ih =>
    rw [trace] at ran
    obtain ⟨_,_,go⟩ := Option.bind_eq_some_iff.mp ran
    dsimp only at go
    split at go
    · obtain ⟨_,ok,start⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨a,read,h⟩ := Option.bind_eq_some_iff.mp start
      obtain ⟨t,save,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨b,rest,done⟩ := Option.bind_eq_some_iff.mp h
      cases done
      simp only [follow,Option.some.injEq,Prod.mk.injEq] at has
      obtain ⟨rfl,rfl⟩ := has
      simp [guard] at ok
      exact ⟨s,fuel,ok,read,by rw [save]; exact rest⟩
    split at go <;> try contradiction
    · exact ih go has
    · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
      exact ih next has
    · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
      split at next <;> try contradiction
      · exact ih next has
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      contradiction
    · obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨_,rest,done⟩ := Option.bind_eq_some_iff.mp next
      cases done
      exact ih rest has
    · unfold CodePoolMachine.finish at go
      obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
      obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      contradiction
    · split at go
      · split at go <;> try contradiction
        obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp go
        cases done
        contradiction
      exact ih go has
    · obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
      exact ih next has

theorem boundary {f : File} (ok : CodePoolTable.Verified f) :
    ∃ st left, Live st ∧ CodeFillBlocks.slice f 6796 85 = CodeFillBlocks.expected.words ∧
      ∀ m regs, Allowed m →
        (resume (after st m regs)).bind (trace f direction left 6881) = some payments := by
  have run := ok.internal
  unfold extract at run
  obtain ⟨_,_,step⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨st,left,checked,_,next⟩ := reached step
    (show follow settle = some (.result 6790 2,payments) by rfl)
  obtain ⟨_,_,live,code⟩ := CodeFillBlocks.checked checked
  refine ⟨st,left,live,code,fun m regs allowed => ?_⟩
  rw [CodePoolIsolation.masked live.1 allowed]
  exact next

end SoraSwap.CodeFillContinuation
