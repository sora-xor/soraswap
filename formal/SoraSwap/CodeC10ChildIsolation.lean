/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildPrivacy
import SoraSwap.CodeC10ChildJournal

/-! Run both full trees from host choices, allowing separate stale
memory at every invocation. This relation assumes no equality of
branches, replies, successful admissions or computed journals. -/
namespace SoraSwap.CodeC10ChildIsolation
open CodeC10ChildTree (Env Output Choice consWrite consCall walk run)
open CodeC10ChildPrivacy (Safe launched)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestIsolation (Same Children outputs)
open CodeC10MemoryPort (Mirrors)

inductive Parallel : List Choice → List Choice → Prop where
  | nil : Parallel [] []
  | cons {address e n sub children xs ys} :
      Safe e n → Parallel sub children → Parallel xs ys →
      Parallel (.child address e sub::xs) (.child address {e with mem := n} children::ys)

def Equivalent (x y : Output) :=
  x.principals = y.principals ∧ Children x.children y.children

variable {env : Env} {fuel : Nat} {j k : Invocation} {vs : List Occurrence}
  {xs ys : List Choice} {a b : Output}

theorem Parallel.symm (p : Parallel xs ys) : Parallel ys xs := by
  induction p with
  | nil => exact .nil
  | cons h _ _ sub rest => exact .cons h.symm sub rest

theorem walkPair (same : Same j k) (p : Parallel xs ys) :
    Mirrors Equivalent (walk env fuel j vs xs) (walk env fuel k vs ys) := by
  intro out ok
  induction fuel generalizing j k vs xs ys out with
  | zero =>
    cases vs with
    | nil =>
      cases p with
      | nil => cases Option.some.inj ok; exact ⟨_,rfl,rfl,.nil⟩
      | cons => contradiction
    | cons => contradiction
  | succ fuel ih =>
    cases vs with
    | nil =>
      cases p with
      | nil => cases Option.some.inj ok; exact ⟨_,rfl,rfl,.nil⟩
      | cons => contradiction
    | cons v vs =>
      simp only [walk] at ok ⊢
      split at ok
      · rename_i id
        rw [ite_eq_left id]
        cases p with
        | nil => contradiction
        | @cons address e n sub children rest others safe left right =>
          obtain ⟨child,go,next⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨cs,ran,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨inside,before,next⟩ := Option.bind_eq_some_iff.mp next
          obtain ⟨after,tail,eq⟩ := Option.bind_eq_some_iff.mp next
          cases Option.some.inj eq
          obtain ⟨other,go',childSame⟩ := launched (env := env) same safe go
          have ran' := (outputs childSame).2.symm.trans ran
          obtain ⟨x,head,ps,subtrees⟩ := ih childSame left inside before
          obtain ⟨y,done,qs,trees⟩ := ih same right after tail
          refine ⟨consCall k v other x y,?_,?_,.cons childSame subtrees trees⟩
          · simp [go',ran',head,done]
          · simp only [consCall,ps,qs]
            cases same
            rfl
      · rename_i id
        rw [ite_eq_right id]
        obtain ⟨kind,found,next⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨after,later,eq⟩ := Option.bind_eq_some_iff.mp next
        cases Option.some.inj eq
        obtain ⟨y,done,ps,trees⟩ := ih same p after later
        refine ⟨consWrite k v y,by simp [found,done],?_,trees⟩
        simp only [consWrite,ps]
        cases same
        rfl

theorem paired (same : Same j k) (p : Parallel xs ys) :
    Mirrors Equivalent (run env fuel j xs) (run env fuel k ys) := by
  intro out ok
  obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨vs,ran,go⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨other,done,eq⟩ := walkPair same p out go
  refine ⟨other,?_,eq⟩
  have sameOrigin : CodeC10ChildLaunch.admits env.files env.bundle j =
      CodeC10ChildLaunch.admits env.files env.bundle k := by cases same; rfl
  rw [sameOrigin] at g
  exact Option.bind_eq_some_iff.mpr ⟨_,g,Option.bind_eq_some_iff.mpr
    ⟨vs,(outputs same).2.symm.trans ran,done⟩⟩

theorem equal (same : Same j k) (p : Parallel xs ys) :
    (run env fuel j xs).map Output.principals = (run env fuel k ys).map Output.principals :=
  CodeC10GuestPrivacy.project (paired same p) (paired same.symm p.symm) (fun _ _ eq => eq.1)

end SoraSwap.CodeC10ChildIsolation
