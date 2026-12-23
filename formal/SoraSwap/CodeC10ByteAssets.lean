/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ByteTrace
import SoraSwap.CodeC10Events

/-! Asset services reached by byte-PC replay. The terminal setup, including
its reverse visit history, is reconstructed from that same replay. Each host
dispatch still has to select the named child at the observed call site. -/
namespace SoraSwap.CodeC10ByteAssets
open AssetAccess (Entry Op)
open CodeC10Policy (Loaded)
open CodeC10Image (Root text)
open CodeC10Dispatch (Table Visit rows)
open CodeC10Chain (Location Trace)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10ByteTrace (Trail state previous replay reconstruct)
open CodeC10TargetFlow (Sequential)
open CodeC10TargetRows (Call)
open CodeC10Coverage (Verified Covered)
open CodeC10Entry (title span)
open CodeC10Catalog (book)
open CodePolicy (number)
open CodeCatalog (Card)

structure Site (x : Loaded) (r : Root) (t : Trail) (id : Nat) : Prop where
  inputs : ∃ bs : List Bank, replay x.file r bs = some t
  service : fetchAt x.file t.frame.pc = some (.syscall id)

structure Write (files : List Loaded) (table : Table) (x : Loaded) (r : Root)
    (t : Trail) (op : Op) (c : Card) : Prop where
  card : c ∈ CodeC10Entry.cards x
  pc : c.pc = (state x.file t).pc
  operation : c.op = op
  source : ∃ fn ∈ AssetBindings.all, fn.name = c.name ∧ fn.writes[c.ordinal]? = some c.write
  calls : CodeLocal.Calls x.file.owner (title x r) c.name
  setup : Sequential (text x.file) (r.address / 4) c.pc (span c) (previous x.file t)
  delivery : CodeC10Delivery.Delivered x c
  inputs : Covered files table x c
  unique : ∀ d ∈ book, d.owner = x.file.owner → d.pc = (state x.file t).pc → d = c

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y : Loaded} {r u : Root} {a e : Entry} {t : Trail} {id : Nat} {op : Op}

theorem hit (root : r ∈ x.directory) (site : Site x r t id) :
    CodeC10ByteTrace.Path x.file r t (state x.file t) (previous x.file t) ∧
    CodeC10TargetRows.op x.file (state x.file t).pc = some (.syscall id) ∧
    CodeC10Control.instruction (text x.file) (state x.file t).pc = .host id ∧
    CodeFlow.within (CodeFlow.need id) r.mask ∧ id ∉ CodeDispatch.excluded := by
  obtain ⟨bs,pass⟩ := site.inputs
  have path := (reconstruct x.proof root pass).1
  obtain ⟨word,inst,allowed,_,safe,_⟩ := CodeC10ByteTrace.host x.proof root path site.service
  exact ⟨path,word,inst,allowed,safe⟩

theorem writer (ok : Verified files bundle table) (mem : x ∈ files)
    (root : r ∈ x.directory) (site : Site x r t (number op)) :
    ∃ c, Write files table x r t op c := by
  obtain ⟨path,_,inst,_⟩ := hit root site
  have direct : CodePublish.Direct (number op) := by cases op <;> decide
  obtain ⟨c,listed,owner,pc,same,source,calls,setup,selected,packet,unique⟩ :=
    CodeC10Entry.reached ok.delivery.writers mem root path.history direct inst
  have eq : c.op = op := by
    revert same
    generalize c.op = value
    cases value <;> cases op <;> decide
  subst op
  exact ⟨c,CodeC10Entry.member.mpr ⟨listed,owner⟩,pc,rfl,source,calls,setup,
    fun _ => CodeC10Origin.delivered selected packet,CodeC10Coverage.inputs ok mem listed owner,unique⟩

theorem visit (place : Location files a x r) (site : Site x r t 0xa9) :
    Visit files a x r (state x.file t) (previous x.file t) := by
  obtain ⟨path,word,_⟩ := hit place.root site
  exact ⟨place.loaded,place.root,place.name,path.history,word⟩

theorem nested (ok : Verified files bundle table) (mem : a ∈ bundle)
    (place : Location files a x r) (site : Site x r t 0xa9) :
    ∃ cs, ((x.file,x.directory),cs) ∈ (rows files).zip table ∧
      ∃ c ∈ cs, c.site.pc = (state x.file t).pc ∧
      CodeC10Dispatch.Resolved files a x r (state x.file t) (previous x.file t) c ∧
      ∀ d ∈ cs, d.site.pc = (state x.file t).pc → d = c :=
  CodeC10Dispatch.available ok.delivery.chain.dispatch mem (visit place site)

/-- Each invocation supplies only entry identities, the observed dispatch
choice and a byte replay. No symbolic steps or operand histories are inputs. -/
inductive Route (files : List Loaded) (bundle : List Entry) (table : Table)
    (id : Nat) (last : Trail) : Entry → Loaded → Root → Entry → Loaded → Root → Prop
  | here {a : Entry} {x : Loaded} {r : Root} : Location files a x r → Site x r last id →
      Route files bundle table id last a x r a x r
  | more {a b e : Entry} {x y z : Loaded} {r v u : Root} {caller : Trail}
      {cs : List Call} {c : Call} :
      Location files a x r → Site x r caller 0xa9 →
      ((x.file,x.directory),cs) ∈ (rows files).zip table →
      c ∈ cs → c.site.pc = (state x.file caller).pc → b ∈ bundle → b.name = c.site.name →
      Route files bundle table id last b y v e z u →
      Route files bundle table id last a x r e z u

theorem chain (ok : Verified files bundle table) (mem : a ∈ bundle)
    (route : Route files bundle table id t a x r e y u) :
    Trace files bundle table id a x r ∧ CodeC10Delivery.Path files bundle table a x r e y u ∧
    e ∈ bundle ∧ Location files e y u ∧ Site y u t id ∧ Trace files bundle table id e y u := by
  induction route with
  | here place site =>
    obtain ⟨path,word,_⟩ := hit place.root site
    have tr := Trace.localSite (bundle := bundle) (table := table) (id := id)
      place (CodeC10TargetFlow.run path.history) word
    exact ⟨tr,.here place,mem,place,site,tr⟩
  | more place site row listed pc child name _ ih =>
    obtain ⟨tr,path,tail⟩ := ih child
    have call := visit place site
    have choice := CodeC10Dispatch.resolve ok.delivery.chain.dispatch mem call row listed pc
    have dest := CodeC10Chain.linked ok.delivery.chain choice name (CodeC10Chain.location tr)
    exact ⟨.through call row listed pc child dest tr,.more call row listed pc child dest path,tail⟩

theorem authorized (ok : Verified files bundle table) (mem : a ∈ bundle)
    (route : Route files bundle table (number op) t a x r e y u) :
    CodeTrace.Permission bundle a op ∧ CodeTrace.Permission bundle e op ∧
    CodeC10Delivery.Path files bundle table a x r e y u ∧
    ∃ c, Write files table y u t op c := by
  obtain ⟨tr,path,found,place,site,last⟩ := chain ok mem route
  exact ⟨CodeC10Chain.permission ok.delivery.chain mem op tr,
    CodeC10Chain.permission ok.delivery.chain found op last,path,writer ok place.loaded place.root site⟩

theorem readOnly (ok : Verified files bundle table) (mem : a ∈ bundle)
    (view : a.mutable = false) : ¬ Route files bundle table (number op) t a x r e y u := by
  intro route
  have change := (authorized ok mem route).1.mutable
  simp [view] at change

end SoraSwap.CodeC10ByteAssets
