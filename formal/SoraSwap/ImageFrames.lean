/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageEvidence
import SoraSwap.AssetFrame

/-!
Check every writer call edge against the same manifest. The frame
theorem applies at every helper depth, including the frame in which
a forwarded operand is resolved and the final direct write.
-/
namespace SoraSwap.ImageFrames
open ComparedImages (Image Report Reach)
open ImageCatalog (Spec Plan Catalog)
open ImageEvidence (Bound Accepted Instance Snapshot)
open AssetBinding (Function Call Chain)
open AssetInstruction (Instances)
open AssetFrame (Context follow)
open AssetBindings (owners)
open AssetOperands (writer)

def permits (s : Spec) (c : Call) :=
  (owners.lookup c.target).any fun target => decide (target = s.name ∨ target ∈ s.targets)

def check (plan : Plan) (fs : List Function) :=
  fs.all fun f => plan.any fun s => decide (owners.lookup f.name = some s.name) &&
    f.calls.all (permits s)

def Graph (plan : Plan) (fs : List Function) :=
  ∀ f ∈ fs, ∃ s ∈ plan, owners.lookup f.name = some s.name ∧
    ∀ c ∈ f.calls, ∃ next, owners.lookup c.target = some next ∧
      (next = s.name ∨ next ∈ s.targets)

variable {plan : Plan} {files : List Image} {reports : List Report} {x : Snapshot}
  {fs : List Function} {n : Nat} {db : Instances n} {ctx : Context} {base : Image}
  {owner name : String} {a : Instance} {s : Spec} {file : Image}

theorem check_iff : check plan fs = true ↔ Graph plan fs := by
  simp only [check,Graph,permits,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,Option.any_eq_true]

structure Linked (plan : Plan) (files : List Image) (reports : List Report)
    (x : Snapshot) (db : Instances n) : Prop where
  catalog : Catalog plan files reports
  snapshot : Accepted plan files x
  imports : db.imported = x.imported

structure Here (plan : Plan) (files : List Image) (reports : List Report) (x : Snapshot)
    (base : Image) (ctx : Context) (name owner : String) : Prop where
  label : owners.lookup name = some owner
  observed : ∃ a s file, Bound plan files x a s file ∧ a.address = ctx.current ∧
    a.contract = owner ∧ Reach reports base file

theorem advance (world : Linked plan files reports x db)
    (here : Here plan files reports x base ctx name owner)
    (spec : s ∈ plan) (matchesOwner : owners.lookup name = some s.name)
    {callee next : String} (call : owners.lookup callee = some next)
    (edge : next = s.name ∨ next ∈ s.targets) (cross : next ≠ owner) :
    ∃ addr, db.imported ctx.current next = some addr ∧
      Here plan files reports x base ⟨addr,some ctx.current⟩ callee next := by
  obtain ⟨a,t,image,bound,addr,key,path⟩ := here.observed
  have eq := Option.some.inj (here.label.symm.trans matchesOwner)
  have same := world.catalog.byName bound.spec spec (bound.key.trans (key.trans eq))
  subst t
  have imp := edge.resolve_left (fun h => cross (h.trans eq.symm))
  obtain ⟨b,u,child,loaded,childKey,imported,r,present,root,used⟩ :=
    world.snapshot.imported world.catalog bound imp
  rw [world.imports,← addr]
  exact ⟨b.address,imported,call,b,u,child,loaded,rfl,childKey,
    .step (root.symm ▸ path) present used⟩

def Covers (plan : Plan) (files : List Image) (reports : List Report) (x : Snapshot)
    (db : Instances n) (base : Image) (ctx : Context) (name owner : String) (calls : List Call) :=
  ∀ before after, calls = before ++ after →
    ∃ dst next, follow db ctx owner before = some dst ∧
      Here plan files reports x base dst (writer name before) next

theorem chain {i : Nat} {op : AssetAccess.Op} {f : Function} {labels : List String}
    {calls : List Call} {write : AssetBinding.Write}
    (world : Linked plan files reports x db) (graph : Graph plan fs)
    (member : f ∈ fs) (here : Here plan files reports x base ctx f.name owner)
    (source : Chain fs i op f labels calls write) :
    Covers plan files reports x db base ctx f.name owner calls := by
  induction source generalizing owner ctx with
  | direct =>
    intro before after cut
    cases before with
    | nil => exact ⟨ctx,owner,rfl,here⟩
    | cons => contradiction
  | @step f g c j ls cs _ pos child named _ _ ih =>
    intro before after cut
    cases before with
    | nil => exact ⟨ctx,owner,rfl,here⟩
    | cons head rest =>
      rw [List.cons_append,List.cons.injEq] at cut
      obtain ⟨rfl,tail⟩ := cut
      obtain ⟨s,mem,eq,all⟩ := graph f member
      obtain ⟨next,who,edge⟩ := all c (List.mem_of_getElem? pos)
      have rename : writer f.name (c :: rest) = writer g.name rest := by
        simp [writer,named]
      rw [rename]
      by_cases same : next = owner
      · subst next
        have h : Here plan files reports x base ctx g.name owner :=
          ⟨named.symm ▸ who,here.observed⟩
        obtain ⟨dst,k,ok,atSite⟩ := ih child h rest after tail
        exact ⟨dst,k,by simp [follow,who,ok],atSite⟩
      obtain ⟨addr,read,via⟩ := advance world here mem eq who edge same
      rw [← named] at via
      obtain ⟨dst,k,ok,atSite⟩ := ih child via rest after tail
      exact ⟨dst,k,by simp [follow,who,same,read,ok],atSite⟩

end SoraSwap.ImageFrames
