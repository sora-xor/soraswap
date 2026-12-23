/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaPresence
import SoraSwap.CodeRwaGuards

/-!
A method and its host replies distinguish every pair of paths.
The observer only needs replies to queries on the executed prefix.
-/
namespace SoraSwap.CodeRwaDeterminism
open CodeRwaMachine (Path Event Cell target comparison interpret)
open CodeRwaSpec (spec paths exhaustive)
open CodePolicy (Loaded)

abbrev Responses := Event → Option Bool

def answer (p : Path) : Responses
  | .lookup key => (target key).map p.present
  | .definition _ => if p = .request .noDefinition then none else some p.scale
  | .test code lhs rhs => comparison p code lhs rhs
  | _ => none

def diverge (p q : Path) : List Event → List Event → Bool
  | e :: xs, f :: ys => e == f && (answer p e != answer q f || diverge p q xs ys)
  | _,_ => false

def separated (p q : Path) :=
  p.action != q.action || p == q || diverge p q (spec p).log (spec q).log

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem pairwise : paths.all (fun p => paths.all (separated p)) = true := by decide +kernel

def Consistent (host : Responses) (p : Path) (xs : List Event) :=
  ∀ e ∈ xs, answer p e = host e

private theorem agreement {p q : Path} {xs ys : List Event} {host : Responses}
    (left : Consistent host p xs) (right : Consistent host q ys) :
    diverge p q xs ys = false := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih =>
    cases ys with
    | nil => rfl
    | cons f ys =>
      by_cases eq : e = f
      · subst f
        have same := (left e (by simp)).trans (right e (by simp)).symm
        have rest := ih (ys := ys) (fun _ h => left _ (List.mem_cons_of_mem _ h))
          (fun _ h => right _ (List.mem_cons_of_mem _ h))
        simp [diverge,same,rest]
      · simp [diverge,eq]

theorem unique {x : Loaded} {host : Responses} {p q : Path} {s t : CodeRwaMachine.Result}
    (ok : CodeRwaImage.Checked x) (method : p.action = q.action)
    (one : interpret x.file p = some s) (two : interpret x.file q = some t)
    (left : Consistent host p s.log) (right : Consistent host q t.log) :
    p = q ∧ s = t := by
  rw [CodeRwaTrace.image ok] at one two
  cases Option.some.inj one
  cases Option.some.inj two
  have pair := List.all_eq_true.mp (List.all_eq_true.mp pairwise p (exhaustive p)) q (exhaustive q)
  simp [separated,method,agreement left right] at pair
  exact ⟨pair,congrArg spec pair⟩

end SoraSwap.CodeRwaDeterminism
