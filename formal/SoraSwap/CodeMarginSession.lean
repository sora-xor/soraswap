/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginScope
import SoraSwap.CodeMarginPrivacy
import SoraSwap.CodeMarginRead

/-! Agreement of the visible account data survives a pair of calls with
equal admission decisions, even with different policies and ledgers. -/
namespace SoraSwap.CodeMarginSession
open CodeMarginScope (Scope Same Pair context)
open CodeMarginHistory (Attempt)
open CodeMarginBook (single Book)
open CodeMarginRead (View visible health)
open CodeMarginCommit (Presence execute)
open MarginExecution (Config State)
open CodePolicy (Loaded)

variable {n m : Nat} {b : Scope m} {s t : State n m} {d : Presence} {c : Config n}
  {grant other : Ledger.Admit n} {a : Attempt n m}

def commit (file : CodeImage.File) (d : Presence) (c : Config n) (s : State n m) (a : Attempt n m) :=
  (execute file d c s a).getD s

def book (c : Config n) (s : State n m) := single c s true (fun _ => true)

theorem view (same : Same b s t) (v : View m 1) :
    visible (book c s) v = visible (book c t) v := by
  cases v with
  | main | market => rfl
  | penalty => simp [visible,book,single,Book.rate,same.rate]
  | health i | approval i =>
    have pair := same.rows i
    cases left : s.account i <;> cases right : t.account i <;>
      simp only [left,right,Pair] at pair <;> try contradiction
    · simp [visible,health,book,single,left,right]
    rename_i x y
    cases y
    have eq := pair.1
    dsimp at eq
    cases eq
    simp [visible,health,book,single,left,right]

theorem preserve {x : Loaded} (ok : CodeMarginImage.Checked x) (same : Same b s t)
    (decision : (execute x.file d c s (context a grant)).isSome =
      (execute x.file d c t (context a other)).isSome) :
    Same b (commit x.file d c s (context a grant)) (commit x.file d c t (context a other)) := by
  unfold commit
  simp only [CodeMarginCommit.applied ok] at decision ⊢
  cases one : CodeMarginHistory.execute c s (context a grant) <;>
    cases two : CodeMarginHistory.execute c t (context a other) <;>
    rw [one,two] at decision <;> try contradiction
  · exact same
  · exact CodeMarginScope.both same one two

end SoraSwap.CodeMarginSession
