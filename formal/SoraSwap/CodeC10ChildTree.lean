/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildLaunch

/-! Reconstruct the synchronous tree in program order. Each dispatch
consumes one host choice. No invocation, principal list or child table
is supplied by the caller. The recursion budget limits proof replay
and is separate from the gas of the guest. -/
namespace SoraSwap.CodeC10ChildTree
open CodeC10ChildLaunch (Registry launch Forwarded admits admitted)
open CodeC10GuestTree (Tree Principal Weave Closed descend)
open CodeC10GuestCalls (Invocation Origin place)
open CodeC10GuestHistory (Occurrence)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10ArgumentBrowser (Seed)
open CodePolicy (number)
open AssetAccess (Entry Op)

inductive Choice where
  | child (address : String) (seed : Seed) (inside : List Choice)

structure Env where
  files : List Loaded
  bundle : List Entry
  table : Table
  resolve : Registry

structure Output where
  children : List Tree
  principals : List Principal

def consWrite (j : Invocation) (v : Occurrence) (out : Output) : Output :=
  ⟨out.children,⟨[],place j v⟩::out.principals⟩

def consCall (j : Invocation) (v : Occurrence) (k : Invocation) (sub out : Output) : Output :=
  ⟨.node k sub.children::out.children,
    sub.principals.map (descend (place j v)) ++ out.principals⟩

def op (id : Nat) : Option Op :=
  [.transfer,.mint,.burn,.register].find? fun x => number x == id

def walk (env : Env) :
    Nat → Invocation → List Occurrence → List Choice → Option Output
  | _,_,[],[] => some ⟨[],[]⟩
  | _,_,[],_::_ => none
  | 0,_,_::_,_ => none
  | fuel+1,j,v::vs,choices => do
    if v.id = 0xa9 then
      let .child address seed sub :: rest := choices | none
      let k ← launch env.files env.bundle env.table env.resolve j v address seed
      let ys ← k.calls
      let inside ← walk env fuel k ys sub
      let after ← walk env fuel j vs rest
      return consCall j v k inside after
    else
      let _ ← op v.id
      return consWrite j v (← walk env fuel j vs choices)

def run (env : Env) (fuel : Nat) (j : Invocation) (choices : List Choice) := do
  guard (admits env.files env.bundle j)
  let vs ← j.calls
  walk env fuel j vs choices

inductive Linked (env : Env) :
    Invocation → List Occurrence → List Choice → Output → Prop where
  | nil {j} : Linked env j [] [] ⟨[],[]⟩
  | write {j v vs choices out} (kind : Op) :
      v.id = number kind → Linked env j vs choices out →
      Linked env j (v::vs) choices (consWrite j v out)
  | call {j v vs choices out k ys inside address seed sub} :
      v.id = 0xa9 → Forwarded env.files env.bundle env.table env.resolve j v address seed k →
      k.calls = some ys → Linked env k ys sub inside → Linked env j vs choices out →
      Linked env j (v::vs) (.child address seed sub :: choices) (consCall j v k inside out)

def Complete (env : Env) (j : Invocation) (choices : List Choice) (out : Output) :=
  Origin env.files env.bundle j ∧ ∃ vs, j.calls = some vs ∧ Linked env j vs choices out

variable {env : Env} {fuel : Nat} {j : Invocation} {vs : List Occurrence}
  {choices : List Choice} {out : Output}

theorem weave (linked : Linked env j vs choices out) :
    Weave env.files env.bundle env.table j vs out.children out.principals := by
  induction linked with
  | nil => exact .nil
  | write kind id _ ih => exact .write kind id ih
  | call id bound ran _ _ left right =>
      exact .call id bound.edge bound.origin ran left right

theorem closed (ok : Complete env j choices out) :
    Closed env.files env.bundle env.table j out.children out.principals := by
  obtain ⟨origin,_,ran,linked⟩ := ok
  exact ⟨origin,_,ran,weave linked⟩

theorem linked (schemas : CodeC10ChildSchema.Verified env.files env.table)
    (chain : CodeC10Chain.Verified env.files env.bundle env.table)
    {all : List Occurrence} (ran : j.calls = some all) (part : vs ⊆ all)
    (go : walk env fuel j vs choices = some out) : Linked env j vs choices out := by
  induction fuel generalizing j vs all choices out with
  | zero =>
    cases vs with
    | nil =>
      cases choices with
      | nil => cases Option.some.inj go; exact .nil
      | cons => contradiction
    | cons => contradiction
  | succ fuel ih =>
    cases vs with
    | nil =>
      cases choices with
      | nil => cases Option.some.inj go; exact .nil
      | cons => contradiction
    | cons v vs =>
      have tail : vs ⊆ all := fun _ h => part (List.mem_cons_of_mem _ h)
      simp only [walk] at go
      split at go
      · rename_i id
        cases choices with
        | nil => contradiction
        | cons choice rest =>
          cases choice with
          | child address seed sub =>
            obtain ⟨k,spawn,next⟩ := Option.bind_eq_some_iff.mp go
            obtain ⟨ys,done,next⟩ := Option.bind_eq_some_iff.mp next
            obtain ⟨inside,before,next⟩ := Option.bind_eq_some_iff.mp next
            obtain ⟨after,later,eq⟩ := Option.bind_eq_some_iff.mp next
            cases Option.some.inj eq
            exact .call id (CodeC10ChildLaunch.forwarded schemas chain ran
              (part List.mem_cons_self) spawn) done (ih done (List.Subset.refl _) before)
              (ih ran tail later)
      · obtain ⟨kind,found,next⟩ := Option.bind_eq_some_iff.mp go
        obtain ⟨after,later,eq⟩ := Option.bind_eq_some_iff.mp next
        cases Option.some.inj eq
        have hit : number kind = v.id := by simpa using (List.find?_some found)
        exact .write kind hit.symm (ih ran tail later)

theorem complete (schemas : CodeC10ChildSchema.Verified env.files env.table)
    (chain : CodeC10Chain.Verified env.files env.bundle env.table)
    (ok : run env fuel j choices = some out) : Complete env j choices out := by
  obtain ⟨_,g,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨all,ran,go⟩ := Option.bind_eq_some_iff.mp rest
  simp [guard] at g
  exact ⟨admitted.mp g,all,ran,linked schemas chain ran (List.Subset.refl _) go⟩

theorem count (ok : Linked env j vs choices out) :
    choices.length = (vs.filter fun v => v.id == 0xa9).length ∧
    out.children.length = choices.length := by
  induction ok with
  | nil => simp
  | write kind id _ ih => simp [consWrite,id,CodeC10GuestTree.distinct kind,ih.1,ih.2]
  | call id _ _ _ _ _ ih => simp [consCall,id,ih.1,ih.2]

end SoraSwap.CodeC10ChildTree
