/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Resolved

/-!
Functional and two-run results for the C10 publication events and the
asset service frame. Memory is interpreted only at a known location of
the current activation. Both runs may use different pointer conventions.
Only the publication window is observed here.
-/
namespace SoraSwap.CodeC10Visible
open CodeC10Resolved (Site input decode dependencies)
open CodeResolved (Dependency Arg)
open CodeRecipes (Job Goal profile)
open CodeC10Recipes (entry)
open CodeFacts (Word Bank)
open CodeCatalog (Card Place)
open CodeC10Image (File)
open CodeC10Policy (Loaded)
open CodePolicy (number)
open CodeSelection (Algebra eval)
open CodeOrigin (term)
open CodeC10Origin (start stop)
open CodeDelivery (Preserves values)
open CodePublish (Primitives frame)

variable {α β γ : Type} {x : Loaded} {c : Card} {j : Job} {g : Goal}
    {found : Nat → Bool} {s : Bank} {a : Algebra α} {view : α → β} {host : Primitives α}
    {meaning : Dependency → β} {arg : Arg}

structure Reads (x : Loaded) (j : Job) (s : Bank) (a : Algebra α)
    (view : α → β) (meaning : Dependency → β) : Prop where
  authority : view a.authority = meaning .authority
  subject : view a.subject = meaning .subject
  scope : view a.zero = meaning .scope
  state : ∀ key k schema ty, CodeC10Origin.Scalar x.file key k schema →
    AssetBindings.scalars.lookup (j.owner,key) = some ty →
    view (eval a (term (.state k schema))) = meaning (.scalar key ty)
  memory : ∀ loc w d, (CodeC10Track.inspect loc).run s = some w → decode j w = some d →
    view (eval a (term loc)) = meaning d

theorem earlier (site : Site x c j found g) (words : CodeC10Track.Holds g s)
    (reads : Reads x j s a view meaning) (used : arg ∈ c.args)
    (other : CodeDelivery.outside arg.2 = true) :
    ∃ d, input j g arg = some d ∧ view (eval a (term arg.2)) = meaning d := by
  have localWord : input j g arg = (CodeResolved.find g arg).bind fun t => decode j t.2.2 := by
    cases arg with
    | mk name place => cases place <;> first | rfl | contradiction
  obtain ⟨d,eq⟩ := site.typed used
  refine ⟨d,eq,?_⟩
  rw [localWord] at eq
  obtain ⟨t,hit,decoded⟩ := Option.bind_eq_some_iff.mp eq
  unfold CodeResolved.find at hit
  have matchArg : (t.1,t.2.1) = arg := by simpa using List.find?_some hit
  rw [← matchArg]
  exact reads.memory _ _ _ (words _ (List.mem_of_find?_eq_some hit)) decoded

theorem argument (site : Site x c j found g) (words : CodeC10Track.Holds g s)
    (reads : Reads x j s a view meaning) (used : arg ∈ c.args) :
    ∃ d, input j g arg = some d ∧ view (eval a (term arg.2)) = meaning d := by
  have named := site.bound.names arg used
  rcases arg with ⟨name,place⟩
  cases place with
  | authority => exact ⟨_,rfl,reads.authority⟩
  | subject => exact ⟨_,rfl,reads.subject⟩
  | state k schema =>
    obtain ⟨d,hit⟩ := site.typed used
    change (AssetBindings.scalars.lookup (j.owner,name)).map _ = some d at hit
    obtain ⟨ty,foundTy,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_,by simp [input,foundTy],reads.state _ _ _ _ (CodeC10Origin.state named rfl) foundTy⟩
  | _ => exact earlier site words reads used rfl

theorem collect {l : List Arg} (h : ∀ arg ∈ l,
    ∃ d, input j g arg = some d ∧ view (eval a (term arg.2)) = meaning d) :
    ∃ ds, l.mapM (input j g) = some ds ∧
      l.map (fun arg => view (eval a (term arg.2))) = ds.map meaning := by
  induction l with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons arg tail ih =>
    obtain ⟨d,hit,reads⟩ := h arg List.mem_cons_self
    obtain ⟨ds,rest,agree⟩ := ih fun p present => h p (List.mem_cons_of_mem _ present)
    exact ⟨d::ds,by simp [List.mapM_cons,hit,rest],by simp [reads,agree]⟩

def observe (f : File) (c : Card) (a : Algebra α) (p : Primitives α) (view : α → β) := do
  let r ← CodeC10Selection.prepare f a (stop c) c.count
  let t ← CodeC10Publish.run p r (CodeC10Publish.words f c.pc (number c.op))
  return (t.log.map view,(frame (number c.op) t.reg).map view)

structure Execution (x : Loaded) (c : Card) (j : Job) (found : Nat → Bool) (g : Goal)
    (a : Algebra α) (host : Primitives α) (view : α → β) (meaning : Dependency → β) : Prop where
  site : Site x c j found g
  publication : CodeC10Publish.Verified x.file c.pc (number c.op)
  selection : ∃ s, CodeC10Values.Run x.file (profile j found) (entry j) (start c) s ∧
    Reads x j s a view meaning
  keep : Preserves c a host view

theorem publication (e : Execution x c j found g a host view meaning) :
    observe x.file c a host view = some ((values c a).map view,(values c a).map view) := by
  obtain ⟨r,t,setup,_,ran,log,packet⟩ :=
    CodeC10Origin.delivered e.site.bound e.publication a host
  have same : CodeC10Publish.original (number c.op) host r =
      CodePublish.inputs (number c.op) r := by
    have ordinary := e.site.ordinary
    cases kind : c.op <;> first | rfl | contradiction
  have eq := packet.preserves β view (by rw [log]; exact e.keep)
  rw [same,← packet.order,log] at eq
  simp only [observe,setup,ran,Option.bind_eq_bind,Option.bind_some,Option.pure_def,log,eq,values]

theorem delivered (e : Execution x c j found g a host view meaning) :
    ∃ ds, dependencies j g c = some ds ∧
      observe x.file c a host view = some (ds.map meaning,ds.map meaning) := by
  obtain ⟨t,run,reads⟩ := e.selection
  have known := (e.site.reached run).2
  obtain ⟨ds,hit,ordered⟩ := collect (fun _ used => argument e.site known reads used)
  rw [publication e]
  refine ⟨ds ++ (if c.op = .transfer then [.scope] else []),by simp [dependencies,hit],?_⟩
  unfold values CodeOrigin.input
  split <;> simp_all only [CodeOrigin.variables,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,eval,reads.scope,List.append_nil]

theorem disclosure (left : Execution x c j found g a host view meaning)
    {other : Algebra γ} {pub : Primitives γ} {see : γ → β} {interpret : Dependency → β}
    {present : Nat → Bool} (right : Execution x c j present g other pub see interpret) :
    ∃ ds, dependencies j g c = some ds ∧
      (observe x.file c a host view = observe x.file c other pub see ↔
        ∀ d ∈ ds, meaning d = interpret d) := by
  obtain ⟨ds,hit,first⟩ := delivered left
  obtain ⟨more,again,second⟩ := delivered right
  have eq := Option.some.inj (again.symm.trans hit)
  subst more
  exact ⟨ds,hit,by simp only [first,second,Option.some.injEq,Prod.mk.injEq,and_self,List.map_inj_left]⟩

end SoraSwap.CodeC10Visible
