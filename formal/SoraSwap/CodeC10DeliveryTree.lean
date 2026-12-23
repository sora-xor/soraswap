/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryCheck
import SoraSwap.CodeC10ChildIsolation

/-! Check each synchronous return on the already reconstructed tree.
One cursor pair per dispatch describes capacity before publication.
A principal write consumes no pair. No value or pointer is provided
by the cursor transcript. -/
namespace SoraSwap.CodeC10DeliveryTree
open CodeC10ArgumentHeap (Cursor)
open CodeC10ChildTree (Env Choice Output Linked Complete consWrite consCall)
open CodeC10GuestTree (Tree distinct)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10DeliveryCheck (verify Certified certified)
open CodeC10GuestIsolation (Same Children outputs)
open IdSyntax (Profile)

inductive Hint where
  | call (cursor : Cursor) (inside : List Hint)

def visits (vs : List Occurrence) := vs.filter fun v => v.id == 0xa9

def walk (p : Profile) :
    Nat → Invocation → List Occurrence → List Tree → List Hint → Bool
  | _,_,[],[],[] => true
  | n+1,j,v::vs,.node k sub::ts,.call c inner::cs =>
    (verify p j v k c).isSome &&
    k.calls.any (fun ys => walk p n k (visits ys) sub inner) &&
    walk p n j vs ts cs
  | _,_,_,_,_ => false

def replay (p : Profile) (fuel : Nat) (j : Invocation) (ts : List Tree) (cs : List Hint) :=
  j.calls.any fun vs => walk p fuel j (visits vs) ts cs

inductive LinkedReturns (p : Profile) (env : Env) :
    Invocation → List Occurrence → List Tree → List Hint → Prop where
  | nil {j} : LinkedReturns p env j [] [] []
  | call {j v vs k ys sub inner ts cs c} :
      Certified p env j v k c → k.calls = some ys →
      LinkedReturns p env k (visits ys) sub inner → LinkedReturns p env j vs ts cs →
      LinkedReturns p env j (v::vs) (.node k sub::ts) (.call c inner::cs)

def Delivered (p : Profile) (env : Env) (j : Invocation) (ts : List Tree) (cs : List Hint) :=
  ∃ vs, j.calls = some vs ∧ LinkedReturns p env j (visits vs) ts cs

variable {p : Profile} {env : Env} {j k : Invocation} {vs : List Occurrence}
  {xs ys : List Tree} {cs : List Hint} {fuel : Nat} {out : Output} {choices : List Choice}

theorem linked (schemas : CodeC10DeliverySchema.Verified env.files env.table)
    (targets : CodeC10Chain.Verified env.files env.bundle env.table)
    (tree : Linked env j vs choices out)
    (ok : walk p fuel j (visits vs) out.children cs) :
    LinkedReturns p env j (visits vs) out.children cs := by
  induction tree generalizing cs fuel with
  | nil =>
    cases cs with
    | nil => exact .nil
    | cons => cases fuel <;> contradiction
  | write op id _ ih =>
    simp [visits,consWrite,id,distinct op] at ok ⊢
    exact ih ok
  | call id edge ran _ _ left right =>
    rw [visits,List.filter_cons_of_pos (by simp [id])] at ok ⊢
    cases cs with
    | nil => cases fuel <;> contradiction
    | cons hint cs =>
      cases hint with
      | call c inner =>
        cases fuel with
        | zero => contradiction
        | succ n =>
          simp only [consCall,walk,ran,Option.any_some,Bool.and_eq_true,Option.isSome_iff_exists] at ok
          obtain ⟨⟨⟨o,go⟩,sub⟩,after⟩ := ok
          exact .call (certified schemas targets edge go) ran (left sub) (right after)

theorem delivered (schemas : CodeC10DeliverySchema.Verified env.files env.table)
    (targets : CodeC10Chain.Verified env.files env.bundle env.table)
    (tree : Complete env j choices out)
    (ok : replay p fuel j out.children cs) : Delivered p env j out.children cs := by
  obtain ⟨_,all,ran,links⟩ := tree
  rw [replay,ran] at ok
  exact ⟨all,ran,linked schemas targets links ok⟩

theorem count (ok : LinkedReturns p env j vs xs cs) :
    xs.length = vs.length ∧ cs.length = vs.length := by
  induction ok with
  | nil => simp
  | call _ _ _ _ _ rest => simp [rest.1,rest.2]

theorem parallel (same : Same j k) (sub : Children xs ys) :
    walk p fuel j vs xs cs = walk p fuel k vs ys cs := by
  induction sub generalizing j k vs cs fuel with
  | nil => cases vs <;> cases cs <;> cases fuel <;> rfl
  | cons child _ _ inner tail =>
    cases fuel with
    | zero => cases vs <;> rfl
    | succ n =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        cases cs with
        | nil => rfl
        | cons hint cs =>
          cases hint
          rw [walk,walk,CodeC10DeliveryCheck.unchanged same child,(outputs child).2,tail same]
          congr 2
          exact congrArg (Option.any · _) (funext (fun _ => inner child))

theorem isolated (same : Same j k) (sub : Children xs ys) :
    replay p fuel j xs cs = replay p fuel k ys cs := by
  rw [replay,replay,(outputs same).2]
  exact congrArg (fun f => k.calls.any f) (funext (fun _ => parallel same sub))

end SoraSwap.CodeC10DeliveryTree
