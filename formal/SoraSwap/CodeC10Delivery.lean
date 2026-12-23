/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Entry
import SoraSwap.CodeC10Chain

/-!
A direct or delegated operation has a terminal frame. Each hop uses
the bound child file and root. The terminal instruction identifies
the exact source write and has the full setup in its actual history.
-/
namespace SoraSwap.CodeC10Delivery
open AssetAccess (Entry Op)
open CodePolicy (number)
open CodeC10Policy (Loaded)
open CodeC10Image (Root text)
open CodeC10Dispatch (Table Visit rows)
open CodeC10Chain (Location Destination Trace)
open CodeC10TargetRows (Call op)
open CodeC10TargetFlow (History Sequential)
open CodeC10Entry (title span)
open CodeFlow (State)
open CodeCatalog (Card)
open CodeC10Catalog (book)

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  chain : CodeC10Chain.Verified files bundle table
  writers : CodeC10Entry.Verified files

inductive Path (files : List Loaded) (bundle : List Entry) (table : Table) :
    Entry → Loaded → Root → Entry → Loaded → Root → Prop
  | here {a x r} : Location files a x r → Path files bundle table a x r a x r
  | more {a b e : Entry} {x y z : Loaded} {r t u : Root} {s : State}
      {prior : List Nat} {cs : List Call} {c : Call} :
      Visit files a x r s prior → ((x.file,x.directory),cs) ∈ (rows files).zip table →
      c ∈ cs → c.site.pc = s.pc → b ∈ bundle →
      Destination x c y t → Path files bundle table b y t e z u →
      Path files bundle table a x r e z u

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y : Loaded} {r t : Root} {a e : Entry} {id : Nat}

theorem terminal (mem : a ∈ bundle) (trace : Trace files bundle table id a x r) :
    ∃ e y t s, Path files bundle table a x r e y t ∧ e ∈ bundle ∧ Location files e y t ∧
      CodeC10Flow.Run (text y.file) (t.address / 4) s ∧ op y.file s.pc = some (.syscall id) := by
  induction trace with
  | localSite p run word => exact ⟨_,_,_,_,.here p,mem,p,run,word⟩
  | through visit row listed pc child bound _ ih =>
    obtain ⟨e,y,t,s,path,found,result⟩ := ih child
    exact ⟨e,y,t,s,.more visit row listed pc child bound path,found,result⟩

def Delivered (x : Loaded) (c : Card) :=
  ∀ (α : Type) (a : CodeSelection.Algebra α) (p : CodePublish.Primitives α),
    ∃ b s, CodeC10Selection.prepare x.file a (CodeC10Origin.stop c) c.count = some b ∧
      CodeC10Selection.Audited x.file a (CodeC10Origin.stop c) c.count b ∧
      CodeC10Publish.run p b (CodeC10Publish.words x.file c.pc (number c.op)) = some s ∧
      s.log = (CodeOrigin.input c).map (CodeSelection.eval a) ∧
      CodeC10Publish.Delivered (number c.op) p b s

theorem delivery (ok : Verified files bundle table) (mem : a ∈ bundle) (action : Op)
    (trace : Trace files bundle table (number action) a x r) :
    CodeTrace.Permission bundle a action ∧
    ∃ e y t s prior c, Path files bundle table a x r e y t ∧
      e ∈ bundle ∧ Location files e y t ∧ CodeTrace.Permission bundle e action ∧
      History (text y.file) (t.address / 4) s prior ∧
      op y.file s.pc = some (.syscall (number action)) ∧
      c ∈ book ∧ c.owner = y.file.owner ∧ c.pc = s.pc ∧ c.op = action ∧
      (∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write) ∧
      CodeLocal.Calls y.file.owner (title y t) c.name ∧
      Sequential (text y.file) (t.address / 4) c.pc (span c) prior ∧ Delivered y c ∧
      ∀ d ∈ book, d.owner = y.file.owner → d.pc = s.pc → d = c := by
  obtain ⟨e,y,t,s,path,member,place,ran,word⟩ := terminal mem trace
  have live := ((y.proof.all t place.root).execution s ran).1
  obtain ⟨i,decode,_,seen⟩ := CodeC10Image.canonical y.proof live
  have equal := Option.some.inj (decode.symm.trans word)
  subst i
  obtain ⟨prior,history⟩ := CodeC10TargetFlow.history ran
  have direct : CodePublish.Direct (number action) := by cases action <;> decide
  obtain ⟨c,listed,owner,pc,same,source,calls,setup,selected,packet,unique⟩ :=
    CodeC10Entry.reached ok.writers place.loaded place.root history direct seen
  have eq : c.op = action := by
    revert same
    generalize c.op = value
    cases value <;> cases action <;> decide
  subst action
  exact ⟨CodeC10Chain.permission ok.chain mem _ trace,e,y,t,s,prior,c,path,member,place,
    CodeC10Chain.permission ok.chain member _ (.localSite place ran word),
    history,word,listed,owner,pc,rfl,source,calls,setup,
    fun _ => CodeC10Origin.delivered selected packet,unique⟩

end SoraSwap.CodeC10Delivery
