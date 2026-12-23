/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeResolved
import SoraSwap.CodeReturns

/-!
Publication of the selected values. The semantic interface interprets
only typed dependencies, leaving identities, host values, private call
results and the representation of pointers abstract. A read denotes the
value at the read event, which can precede a storage update.
-/
namespace SoraSwap.CodeVisible
open CodeResolved (Dependency Site Arg input decode dependencies)
open CodeRecipes (Job Goal profile)
open CodeFacts (Word Bank)
open CodeCatalog (Card Place)
open CodeImage (Root text)
open CodePolicy (Loaded number)
open CodeSelection (Algebra eval)
open CodeOrigin (start term)
open CodeDelivery (Preserves observe values)
open CodePublish (Primitives)
open CodePassage (History)
open CodeAlias (Machine bank)

variable {α β γ : Type} {files : List Loaded} {x : Loaded} {c : Card} {j : Job} {g : Goal}
    {found : Nat → Bool} {s : Bank} {a : Algebra α} {view : α → β} {host : Primitives α}
    {meaning : Dependency → β} {arg : Arg}

structure Reads (x : Loaded) (j : Job) (s : Bank) (a : Algebra α)
    (view : α → β) (meaning : Dependency → β) : Prop where
  authority : view a.authority = meaning .authority
  subject : view a.subject = meaning .subject
  scope : view a.zero = meaning .scope
  state : ∀ key k schema ty, CodeOrigin.Scalar x.file key k schema →
    AssetBindings.scalars.lookup (j.owner,key) = some ty →
    view (eval a (term (.state k schema))) = meaning (.scalar key ty)
  memory : ∀ loc w d, (CodeTrack.inspect loc).run s = some w → decode j w = some d →
    view (eval a (term loc)) = meaning d

def Captures (x : Loaded) (c : Card) (a : Algebra α) :=
  ∀ p, CodeUser.Matches x c p → a.reg p.reg = a.authority

/-- Obtain all alias values from the checked prior history, without
    assuming which values are in the selected registers. -/
theorem capture (returns : CodeReturns.All files) (mem : x ∈ files)
    {r : Root} {stack before : List Nat} {m : Machine α} (root : r ∈ x.directory)
    (history : History (text x.file) (r.address / 4) ⟨start c,stack⟩ before)
    (cells : ∀ p, CodeUser.Matches x c p → CodeReturns.Isolated x p m before)
    (reg : a.reg = bank (text x.file) m before) (authority : a.authority = m.authority) :
    Captures x c a := by
  intro p matchAlias
  rw [reg,authority,CodeReturns.authority returns mem matchAlias root history (cells p matchAlias)]

theorem earlier (users : CodeUser.All files) (mem : x ∈ files)
    (site : Site x c j found g) (words : CodeTrack.Holds g s) (captured : Captures x c a)
    (reads : Reads x j s a view meaning) (used : arg ∈ c.args)
    (other : CodeDelivery.outside arg.2 = true) :
    ∃ d, input j g arg = some d ∧ view (eval a (term arg.2)) = meaning d := by
  have localWord : input j g arg = if CodeUser.aliasName arg.1 then some .authority
      else (CodeResolved.find g arg).bind fun t => decode j t.2.2 := by
    cases arg with
    | mk name place => cases place <;> first | rfl | contradiction
  rw [localWord]
  split
  · rename_i alias
    have present : arg ∈ CodeUser.aliases c := List.mem_filter.mpr ⟨used,alias⟩
    obtain ⟨p,ok⟩ := users x mem c site.bound.member (List.ne_nil_of_mem present)
    rw [ok.names,List.mem_singleton] at present
    refine ⟨_,rfl,?_⟩
    rw [present]
    change view (a.reg p.reg) = meaning .authority
    rw [captured p ok,reads.authority]
  · rename_i noAlias
    obtain ⟨d,eq⟩ := site.typed used
    rw [localWord,ite_eq_right noAlias] at eq
    obtain ⟨t,hit,decoded⟩ := Option.bind_eq_some_iff.mp eq
    unfold CodeResolved.find at hit
    have matchArg : (t.1,t.2.1) = arg := by simpa using List.find?_some hit
    refine ⟨d,eq,?_⟩
    rw [← matchArg]
    exact reads.memory _ _ _ (words _ (List.mem_of_find?_eq_some hit)) decoded

theorem argument (users : CodeUser.All files) (mem : x ∈ files)
    (site : Site x c j found g) (words : CodeTrack.Holds g s) (captured : Captures x c a)
    (reads : Reads x j s a view meaning) (used : arg ∈ c.args) :
    ∃ d, input j g arg = some d ∧ view (eval a (term arg.2)) = meaning d := by
  have named := site.bound.delivery.selection.names arg used
  rcases arg with ⟨name,place⟩
  cases place with
  | authority => exact ⟨_,rfl,reads.authority⟩
  | subject => exact ⟨_,rfl,reads.subject⟩
  | state k schema =>
    obtain ⟨d,hit⟩ := site.typed used
    change (AssetBindings.scalars.lookup (j.owner,name)).map _ = some d at hit
    obtain ⟨ty,foundTy,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨_,by simp [input,foundTy],reads.state _ _ _ _ (CodeOrigin.state named rfl) foundTy⟩
  | _ => exact earlier users mem site words captured reads used rfl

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

theorem publication (bound : CodeOrigins.Bound x c) (ordinary : c.op ≠ .register)
    (keep : Preserves c a host view) :
    observe x.file c a host view = some ((values c a).map view) := by
  obtain ⟨regs,prepared,got⟩ := bound.delivery.selection.operands _ a
  have frame := CodeIsolation.delivered (x := x) (a := ⟨host,regs,view⟩) bound.delivery.publication
    (by unfold CodeIsolation.Keeps; dsimp; rw [got]; exact keep)
  rw [values,← got]
  simp only [observe,CodeDelivery.release,prepared,Option.bind_eq_bind,Option.bind_some]
  cases h : c.op with
  | register => contradiction
  | _ => rw [h] at frame; exact frame

structure Execution (x : Loaded) (c : Card) (j : Job) (found : Nat → Bool) (g : Goal)
    (a : Algebra α) (host : Primitives α) (view : α → β) (meaning : Dependency → β) : Prop where
  site : Site x c j found g
  selection : ∃ s, CodeValues.Run x.file (profile j found) j.entry (start c) s ∧ Reads x j s a view meaning
  captured : Captures x c a
  keep : Preserves c a host view

theorem delivered (users : CodeUser.All files) (mem : x ∈ files)
    (e : Execution x c j found g a host view meaning) :
    ∃ ds, dependencies j g c = some ds ∧ observe x.file c a host view = some (ds.map meaning) := by
  obtain ⟨t,run,reads⟩ := e.selection
  have known := (e.site.reached run).2
  obtain ⟨ds,hit,ordered⟩ := collect (fun _ used =>
    argument users mem e.site known e.captured reads used)
  rw [publication e.site.bound e.site.ordinary e.keep]
  refine ⟨ds ++ (if c.op = .transfer then [.scope] else []),by simp [dependencies,hit],?_⟩
  unfold values CodeOrigin.input
  split <;> simp_all only [CodeOrigin.variables,List.map_append,List.map_cons,List.map_nil,
    List.map_map,Function.comp_def,eval,reads.scope,List.append_nil]

theorem disclosure (users : CodeUser.All files) (mem : x ∈ files)
    (left : Execution x c j found g a host view meaning)
    {other : Algebra γ} {pub : Primitives γ} {see : γ → β} {interpret : Dependency → β}
    {present : Nat → Bool} (right : Execution x c j present g other pub see interpret) :
    ∃ ds, dependencies j g c = some ds ∧
      (observe x.file c a host view = observe x.file c other pub see ↔
        ∀ d ∈ ds, meaning d = interpret d) := by
  obtain ⟨ds,hit,first⟩ := delivered users mem left
  obtain ⟨more,again,second⟩ := delivered users mem right
  have eq := Option.some.inj (again.symm.trans hit)
  subst more
  exact ⟨ds,hit,by rw [first,second,Option.some.injEq,List.map_inj_left]⟩

end SoraSwap.CodeVisible
