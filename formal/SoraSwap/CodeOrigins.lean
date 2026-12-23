/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeHelper
import SoraSwap.CodeExposure

/-!
A bidirectional correspondence between projected source writes and
physical sites. Entry-specific paths and both operand windows concern
the same file, function and site. Histories are reverse chronological.
-/
namespace SoraSwap.CodeOrigins
open CodeCatalog (Card book)
open CodePolicy (Loaded number)
open CodeImage (text)
open CodeOrigin (start stop)
open CodePassage (previous History)
open CodePhysical (Index Has sites)
open CodeEntry (cards title)
open AssetAccess (Entry Op)
open CodeTargets (Hash Directory)

def aligned (rs : Index) :=
  ((book.map Card.site).all (sites rs).contains) &&
    (sites rs).all fun s => s.2.2 == 0xa9 || (book.map Card.site).contains s

structure Bound (x : Loaded) (c : Card) : Prop where
  member : c ∈ cards x
  projected : ∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write
  hit : Has x c.pc (number c.op)
  delivery : CodeDelivery.Complete x.file c
  helper : CodeHelper.helper c = true → ∃ p, CodeHelper.Matches x c p
  reach : ∀ r ∈ x.directory, CodeFlow.Reach (text x.file) (r.address / 4) c.pc ↔
    CodeLocal.Calls x.file.owner (title x r) c.name
  visit : ∀ r ∈ x.directory, CodeSteps.Visit (text x.file) (r.address / 4) c.pc ↔
    CodeLocal.Calls x.file.owner (title x r) c.name
  history : ∀ r ∈ x.directory, ∀ (s : CodeFlow.State) prior, s.pc = c.pc →
    History (text x.file) (r.address / 4) s prior →
    CodeLocal.Calls x.file.owner (title x r) c.name ∧
    ∃ before stack, prior = previous c.pc (CodePublish.width (number c.op)) ++
      (previous (stop c) c.count ++ before) ∧
      History (text x.file) (r.address / 4) ⟨start c,stack⟩ before

variable {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}
  {rs : Index} {counts : List Nat} {x : Loaded} {c d : Card}

theorem bind (calls : CodePrincipal.Result files bundle hash dir)
    (rows : CodeEntry.All files) (helpers : CodeHelper.All files)
    (mem : x ∈ files) (here : c ∈ cards x) (hit : Has x c.pc (number c.op)) : Bound x c := by
  obtain ⟨m,checked⟩ := CodeEntry.find rows mem
  obtain ⟨select,_,dist,_⟩ := checked.operands c here
  have frame := calls.direct _ mem _ _ hit
  have reach := fun r root => (checked.roots r root).2 _ here
  refine ⟨here,CodeCatalog.source (CodeEntry.member.mp here).1,hit,⟨select,frame.frame⟩,
    CodeHelper.matched helpers mem here,fun r root => (reach r root).1,
    fun r root => (reach r root).2,?_⟩
  intro r root s prior eq run
  have path := (CodeFlow.stack (CodePassage.run run)).1
  rw [eq] at path
  obtain ⟨middle,saved,split,_,earlier⟩ := frame.history r root s prior eq run
  have safe := CodePassage.bounded checked.control (x.proof.all r root).2.2.1
  have window := (CodePassage.straight checked.control safe (checked.roots r root).1 earlier).1
  change CodePassage.Sequential _ _ (stop c) (CodePassage.distance m (stop c)) middle at window
  rw [dist] at window
  obtain ⟨before,stack,cut,_,history⟩ := window
  exact ⟨(reach r root).1.mp path,before,stack,by rw [split,cut],history⟩

theorem address (a : c ∈ book) (b : d ∈ book) (owner : c.owner = d.owner)
    (pc : c.pc = d.pc) : c = d :=
  ImageCatalog.unique CodeCatalog.physical a b (by simp [Card.address,owner,pc])

theorem ordinal (a : c ∈ book) (b : d ∈ book) (name : c.name = d.name)
    (n : c.ordinal = d.ordinal) : c = d :=
  ImageCatalog.unique CodeCatalog.logical a b (by simp [Card.key,name,n])

def Source (files : List Loaded) :=
  ∀ f ∈ AssetBindings.all, ∀ i w, f.writes[i]? = some w →
    ∃ x ∈ files, ∃ c, Bound x c ∧ c.name = f.name ∧ c.ordinal = i ∧ c.write = w

def Direct (files : List Loaded) :=
  ∀ x ∈ files, ∀ pc op, Has x pc (number op) → ∃ c, Bound x c ∧ c.pc = pc ∧ c.op = op

def Terminal (files : List Loaded) (op : Op) :=
  ∃ x ∈ files, ∃ c, Bound x c ∧ c.op = op ∧
    ∃ r ∈ x.directory, ∃ stack prior,
      History (text x.file) (r.address / 4) ⟨c.pc,stack⟩ prior

structure Result (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) : Prop where
  principal : CodePrincipal.Result files bundle hash dir
  source : Source files
  direct : Direct files
  invoked : ∀ e ∈ bundle, ∀ op, CodeExecution.Invocation files bundle hash dir (number op) e →
    CodeTrace.Permission bundle e op ∧ Terminal files op

theorem verified (calls : CodePrincipal.Result files bundle hash dir)
    (physical : CodePhysical.Result files bundle hash dir rs counts)
    (rows : CodeEntry.All files) (helpers : CodeHelper.All files)
    (same : aligned rs = true) : Result files bundle hash dir := by
  simp only [aligned,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true,beq_iff_eq] at same
  have direct : Direct files := by
    intro y mem pc op hit
    have present := (physical.exact _ _ _).mpr ⟨y,mem,rfl,hit⟩
    have diff : number op ≠ 0xa9 := by cases op <;> decide
    obtain ⟨k,located,eq⟩ := List.mem_map.mp ((same.2 _ present).resolve_left diff)
    simp only [Card.site,Prod.mk.injEq] at eq
    obtain ⟨owner,point,id⟩ := eq
    have code : k.op = op := by
      cases h : k.op <;> cases op <;> simp [h,number] at id ⊢
    rw [← point,← code] at hit
    exact ⟨k,bind calls rows helpers mem (CodeEntry.member.mpr ⟨located,owner⟩) hit,point,code⟩
  refine ⟨calls,?_,direct,?_⟩
  · intro f mem i w atIndex
    obtain ⟨k,listed,name,n,write⟩ := CodeCatalog.covers.mp ⟨f,mem,rfl,atIndex⟩
    have found := same.1 k.site (List.mem_map.mpr ⟨k,listed,rfl⟩)
    obtain ⟨y,loaded,owner,hit⟩ := (physical.exact _ _ _).mp found
    exact ⟨y,loaded,k,bind calls rows helpers loaded
      (CodeEntry.member.mpr ⟨listed,owner.symm⟩) hit,name,n,write⟩
  · intro e mem op call
    obtain ⟨permission,y,loaded,r,root,⟨pc,stack⟩,xs,history,word,_⟩ := calls.invoked e mem op call
    have live := ((y.proof.all r root).2.2.2.2 _ (CodePassage.run history)).1
    obtain ⟨k,ok,rfl,eq⟩ := direct y loaded pc op ⟨live,word,by cases op <;> decide⟩
    exact ⟨permission,y,loaded,k,ok,eq,r,root,stack,xs,history⟩

end SoraSwap.CodeOrigins
