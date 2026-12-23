/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameCalls
import SoraSwap.CodeC10ChildIsolation

/-! Reconstruct all asset windows and synchronous dispatches from the
log interpreter. Equality compares the whole tree, including rejection
for malformed choices, unfinished returns or insufficient fuel. -/
namespace SoraSwap.CodeC10FrameTree
open CodeC10ChildTree (Choice Env Output consCall consWrite op Linked Complete)
open CodeC10ChildLaunch (Registry admits enter site)
open CodeC10GuestTree (Principal)
open CodeC10GuestCalls (Invocation place)
open CodeC10GuestHistory (Occurrence)
open CodeC10ChildSchema (plan)
open CodeC10Directory (lookup)
open CodeC10FrameSetup (Admitted)
open CodeC10FrameCalls (request calls requested called At visited)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10ArgumentBrowser (Seed)
open CodeC10DeliveryOutput (Internal)
open AssetAccess (Entry)

def launch (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (v : Occurrence) (address : String) (e : Seed) := do
  guard (v.id = 0xa9 ∧ resolve address = some e.ctx.image.file.owner)
  let c ← site files table j v
  guard (e.source.name = c.site.name)
  let s ← plan c.site.name
  let d ← lookup e.ctx.image.file (e.root.address/4)
  let t ← request j v c address s d.results
  let k ← enter e d.results t
  guard (admits files bundle k)
  return k

def walk (env : Env) :
    Nat → Invocation → List Occurrence → List Choice → Option Output
  | _,_,[],[] => some ⟨[],[]⟩
  | _,_,[],_::_ => none
  | 0,_,_::_,_ => none
  | fuel+1,j,v::vs,choices => do
    if v.id = 0xa9 then
      let .child address seed sub :: rest := choices | none
      let k ← launch env.files env.bundle env.table env.resolve j v address seed
      let ys ← calls k
      let inside ← walk env fuel k ys sub
      let after ← walk env fuel j vs rest
      return consCall j v k inside after
    else
      let _ ← op v.id
      return consWrite j v (← walk env fuel j vs choices)

def run (env : Env) (fuel : Nat) (j : Invocation) (choices : List Choice) := do
  guard (admits env.files env.bundle j)
  let vs ← calls j
  walk env fuel j vs choices

variable {env : Env} {j k : Invocation} {v : Occurrence} {vs : List Occurrence}
  {choices : List Choice} {out : Output} {fuel : Nat} {address : String} {e : Seed}

theorem launched (ok : Admitted j) (v : Occurrence) (address : String) (e : Seed) :
    launch env.files env.bundle env.table env.resolve j v address e =
    CodeC10ChildLaunch.launch env.files env.bundle env.table env.resolve j v address e := by
  simp only [launch,CodeC10ChildLaunch.launch,requested ok]

theorem loaded (go : CodeC10ChildLaunch.launch env.files env.bundle env.table env.resolve
    j v address e = some k) : Admitted k := by
  simp only [CodeC10ChildLaunch.launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,move,_,_,rfl⟩ := go
  exact CodeC10FrameSetup.child (CodeC10ChildLaunch.started move)

theorem walked (ok : Admitted j) (fuel : Nat) (vs : List Occurrence) (choices : List Choice) :
    walk env fuel j vs choices = CodeC10ChildTree.walk env fuel j vs choices := by
  induction fuel generalizing j vs choices with
  | zero => cases vs <;> cases choices <;> rfl
  | succ n ih =>
    cases vs with
    | nil => cases choices <;> rfl
    | cons v vs =>
      simp only [walk,CodeC10ChildTree.walk]
      by_cases isCall : v.id = 0xa9
      · simp only [ite_eq_left isCall]
        cases choices with
        | nil => rfl
        | cons choice rest =>
          cases choice with
          | child address seed sub =>
            simp only [launched (env := env) ok,bind]
            cases go : CodeC10ChildLaunch.launch env.files env.bundle env.table env.resolve
                j v address seed with
            | none => rfl
            | some k =>
              have child := loaded (env := env) go
              simp only [Option.bind_some,called child,ih child,ih ok]
      · simp only [ite_eq_right isCall,ih ok]

theorem equal (ok : Admitted j) (env : Env) (fuel : Nat) (choices : List Choice) :
    run env fuel j choices = CodeC10ChildTree.run env fuel j choices := by
  simp only [run,CodeC10ChildTree.run,called ok,walked ok]

theorem isolated (ok : Admitted j) (same : CodeC10GuestIsolation.Same j k)
    {ys : List Choice} (p : CodeC10ChildIsolation.Parallel choices ys) :
    (run env fuel j choices).map Output.principals = (run env fuel k ys).map Output.principals := by
  have other : Admitted k := by cases same; exact ok
  rw [equal ok,equal other]
  exact CodeC10ChildIsolation.equal same p

/-- Include the full dispatch path as well as the final asset instruction. -/
def Traced (j : Invocation) (out : Output) :=
  ∀ p ∈ out.principals, ∀ site ∈ p.site :: p.callers,
    ∃ k, (j = k ∨ Internal k out.children) ∧ site = place k site.visit ∧ At k site.visit

theorem trace (linked : Linked env j vs choices out) (ok : Admitted j)
    {all : List Occurrence} (ran : j.calls = some all) (part : vs ⊆ all) : Traced j out := by
  induction linked generalizing all with
  | nil => intro p h; cases h
  | @write j v vs choices out kind id _ ih =>
    intro p mem a hit
    rcases List.mem_cons.mp mem with h|h
    · subst p
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      subst a
      exact ⟨j,.inl rfl,rfl,visited ok ran (part List.mem_cons_self)⟩
    · exact ih ok ran (fun _ hv => part (.tail _ hv)) p h a hit
  | @call j v vs choices out k ys inside address seed sub id edge subRan _ _ inner later =>
    intro p mem a hit
    rcases List.mem_append.mp mem with h|h
    · obtain ⟨q,orig,rfl⟩ := List.mem_map.mp h
      have next : a = place j v ∨ a ∈ q.site :: q.callers := by
        rcases List.mem_cons.mp hit with h|h
        · exact .inr (List.mem_cons.mpr (.inl h))
        · exact (List.mem_cons.mp h).imp_right fun hx => .tail _ hx
      rcases next with rfl|other
      · exact ⟨j,.inl rfl,rfl,visited ok ran (part List.mem_cons_self)⟩
      · obtain ⟨u,whereAt,eq,visit⟩ :=
          inner (CodeC10FrameSetup.forwarded edge) subRan (List.Subset.refl _) q orig a other
        refine ⟨u,.inr ?_,eq,visit⟩
        rcases whereAt with rfl|nested
        · exact .here
        · exact .nested nested
    · obtain ⟨u,whereAt,eq,visit⟩ :=
        later ok ran (fun _ hv => part (.tail _ hv)) p h a hit
      exact ⟨u,whereAt.imp_right (fun hx => .later hx),eq,visit⟩

theorem checked (schemas : CodeC10ChildSchema.Verified env.files env.table)
    (chain : CodeC10Chain.Verified env.files env.bundle env.table) (ok : Admitted j)
    (go : run env fuel j choices = some out) : Complete env j choices out ∧ Traced j out := by
  rw [equal ok] at go
  have tree := CodeC10ChildTree.complete schemas chain go
  refine ⟨tree,?_⟩
  obtain ⟨_,_,ran,linked⟩ := tree
  exact trace linked ok ran (List.Subset.refl _)

end SoraSwap.CodeC10FrameTree
