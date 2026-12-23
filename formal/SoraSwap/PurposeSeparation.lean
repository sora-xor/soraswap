/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeGroup

/-! Every accepted instruction emits at least one effect. Recover the
first instruction from the first authorization context, then cancel the
whole ordered group, preserving repeated equal instructions. -/
namespace SoraSwap.PurposeSeparation
open StateRoot (Bytes Word Conflict)
open PurposeFrames (Instruction original purpose valid)
open PurposeGroup (expand rows project check)
open PurposeEffect (parts)
open QuantityFact (Fact)

def first (xs : List PurposeGroup.Row) := xs.head?.map fun row => row.2.context

variable {x y : Instruction} {xs ys : List Instruction}

theorem head (ok : valid x = true) (xs : List Instruction) :
    first (rows (x :: xs)) = some (purpose x).val := by
  have yes := PurposeGroup.nonempty ok
  rw [PurposeGroup.cons]
  unfold expand
  cases split : parts x with
  | nil => simp [split] at yes
  | cons => rfl

theorem onlyEmpty (ok : xs.all valid = true) (empty : rows xs = []) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x rest =>
    have yes := head (Bool.and_eq_true_iff.mp ok).1 rest
    rw [empty] at yes
    contradiction

def Binding (xs ys : List Instruction) :=
  ¬ Conflict (xs.map original) (ys.map original)

theorem initial (a : valid x = true) (b : valid y = true)
    (bound : Binding (x :: xs) (y :: ys)) (eq : rows (x :: xs) = rows (y :: ys)) :
    x = y := by
  have same := congrArg first eq
  rw [head a,head b] at same
  apply PurposeBinding.unique a b
  exact StateRoot.bind bound List.mem_cons_self List.mem_cons_self (Subtype.ext (Option.some.inj same))

theorem unique (a : xs.all valid = true) (b : ys.all valid = true)
    (bound : Binding xs ys) (eq : rows xs = rows ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact (onlyEmpty b eq.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => exact onlyEmpty a eq
    | cons y ys =>
      obtain ⟨one,left⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨two,right⟩ := Bool.and_eq_true_iff.mp b
      have same := initial one two bound eq
      subst y
      rw [PurposeGroup.cons,PurposeGroup.cons] at eq
      have tail : Binding xs ys := StateRoot.restrict bound
        (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => List.mem_cons_of_mem _ h)
      exact congrArg (x :: ·) (ih left right tail (List.append_cancel_left eq))

theorem unambiguous {fs gs : List (Fact Bytes)}
    (left : check xs fs = true) (right : check ys gs = true) (bound : Binding xs ys)
    (same : fs.map project = gs.map project) : xs = ys := by
  obtain ⟨a,aa⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨b,bb⟩ := Bool.and_eq_true_iff.mp right
  exact unique a b bound ((of_decide_eq_true aa).trans (same.trans (of_decide_eq_true bb).symm))

end SoraSwap.PurposeSeparation
