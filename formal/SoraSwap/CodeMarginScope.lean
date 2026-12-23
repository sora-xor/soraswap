/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMarginMask
import SoraSwap.CodeMarginPosting

/-! Health, approval and penalty are queryable. Owners are required only
for keys on which an owner comparison may publish the stored identity. -/
namespace SoraSwap.CodeMarginScope
open CodeMarginHistory (Attempt)
open CodeMarginSelect (input base)
open CodeMarginMask (mask keep)
open MarginExecution (Config State Account Call Update)
open MarginExecution.Projection (prepare put)

variable {n m : Nat}

abbrev Scope (m : Nat) := Fin m → Prop

def within (b : Scope m) (a : Attempt n m) :=
  match a.method with
  | .account (.deposit _) | .account (.withdraw _) | .account (.approve _) => b a.id
  | _ => True

def Pair (b : Scope m) (i : Fin m) : Option (Account n) → Option (Account n) → Prop
  | none,none => True
  | some x,some y => {x with owner := y.owner} = y ∧ (b i → x.owner = y.owner)
  | _,_ => False

structure Same (b : Scope m) (s t : State n m) : Prop where
  rate : s.penalty = t.penalty
  rows : ∀ i, Pair b i (s.account i) (t.account i)

def context (a : Attempt n m) (auth : Ledger.Admit n) := {a with auth}

variable {b : Scope m} {c : Config n} {s t u v : State n m} {a : Attempt n m}
  {grant other : Ledger.Admit n}

theorem masked (same : Same b s t) (access : within b a) (cfg stored explicit : Bool) :
    mask (input c s (context a grant) cfg stored explicit) =
      mask (input c t (context a other) cfg stored explicit) := by
  have pair := same.rows a.id
  cases left : s.account a.id <;> cases right : t.account a.id <;>
    simp only [left,right,Pair] at pair <;> try contradiction
  · cases meth : a.method with
    | penalty => simp [mask,input,context,base,meth,same.rate,left,right]
    | account call => cases call <;> simp [mask,input,context,base,meth,same.rate,left,right]
  rename_i x y
  obtain ⟨fields,owner⟩ := pair
  cases y
  dsimp at fields
  cases fields
  cases meth : a.method with
  | penalty => simp [mask,input,keep,context,base,meth,same.rate,left,right]
  | account call =>
    cases call <;> simp [within,meth] at access <;>
      simp [mask,input,context,base,keep,meth,same.rate,left,right] <;> exact owner access

theorem updated {call : Call} {p : Nat} {x y : Option (Account n)} {l r : Update n}
    (same : Pair b a.id x y)
    (one : prepare c p a.actor x call = some l)
    (two : prepare c p a.actor y call = some r) :
    Pair b a.id (some l.next) (some r.next) := by
  cases x <;> cases y <;> simp only [Pair] at same <;> try contradiction
  · rw [one] at two
    cases two
    exact ⟨rfl,fun _ => rfl⟩
  rename_i x y
  obtain ⟨fields,owner⟩ := same
  cases y
  dsimp at fields
  cases fields
  cases call <;> simp only [prepare,Option.bind_some,Option.getD_some] at one two <;>
    split at one <;> try contradiction
  all_goals split at two <;> try contradiction
  all_goals cases one; cases two; exact ⟨rfl,owner⟩

theorem both (same : Same b s t)
    (one : CodeMarginHistory.execute c s (context a grant) = some u)
    (two : CodeMarginHistory.execute c t (context a other) = some v) : Same b u v := by
  cases meth : a.method with
  | penalty q =>
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change
      (CodeMarginHistory.penalty (p := q) (by exact meth) one).2
    obtain ⟨_,_,rfl⟩ := MarginExecution.penalty_change
      (CodeMarginHistory.penalty (p := q) (by exact meth) two).2
    exact ⟨rfl,same.rows⟩
  | account call =>
    obtain ⟨l,prep,_,left,rate⟩ := MarginExecution.unpack
      (CodeMarginHistory.acted (call := call) (by exact meth) one)
    obtain ⟨r,ready,_,right,cost⟩ := MarginExecution.unpack
      (CodeMarginHistory.acted (call := call) (by exact meth) two)
    rw [same.rate] at prep
    refine ⟨rate.trans (same.rate.trans cost.symm),?_⟩
    intro i
    by_cases eq : i = a.id
    · subst i
      simpa [left,right,put,context] using updated (a := a) (same.rows _) prep ready
    · simpa [left,right,put,context,eq] using same.rows i

end SoraSwap.CodeMarginScope
