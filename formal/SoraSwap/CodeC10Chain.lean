/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Dispatch

/-!
Keep the loaded file and root in every node of a C10 call chain.
The child of a nested edge must be the same loaded record whose bytes
and directory were checked for that edge. Uniqueness of the qualified
entry names is checked on the loaded records, independently of the
source plans. No digest injectivity assumption is used.
-/
namespace SoraSwap.CodeC10Chain
open AssetAccess (Entry Op)
open CodeC10Policy (Loaded)
open CodeC10Image (Root header text)
open CodeC10Dispatch (Table Visit Executed rows)
open CodeC10TargetRows (Call Bound op)
open CodeFlow (State)
open CodePolicy (number)

def inventory (files : List Loaded) :=
  files.flatMap fun x => x.directory.map (fun r => (x,r))

def qualified (p : Loaded × Root) := p.1.file.owner ++ "." ++ p.2.method

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  dispatch : CodeC10Dispatch.Verified files bundle table
  unique : ((inventory files).map qualified).Nodup

structure Location (files : List Loaded) (a : Entry) (x : Loaded) (r : Root) : Prop where
  loaded : x ∈ files
  root : r ∈ x.directory
  name : a.name = qualified (x,r)

structure Destination (x : Loaded) (c : Call) (y : Loaded) (t : Root) : Prop where
  binding : Bound x.file y.file (CodeDigest.hash y.file) c
  ordinal : y.directory[c.ordinal]? = some t
  method : t.method = c.method
  address : t.address = c.address

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y z : Loaded} {r t u : Root} {a b : Entry} {c : Call} {id : Nat}

theorem directory (x : Loaded) :
    CodeC10Header.entries (header x.file) = x.directory.map (fun r => (r.method,r.address)) := by
  have fixed := x.proof.valid
  simp only [CodeC10Image.layout,Bool.and_eq_true] at fixed
  have decoded := (CodeC10Header.checked (CodeC10Header.extent fixed.1.2).1).1
  exact Option.some.inj (decoded.symm.trans x.proof.directory)

theorem Location.member (p : Location files a x r) : (x,r) ∈ inventory files :=
  List.mem_flatMap.mpr ⟨x,p.loaded,List.mem_map.mpr ⟨r,p.root,rfl⟩⟩

theorem identify (ok : Verified files bundle table)
    (p : Location files a x r) (q : Location files a y t) : x = y ∧ r = t :=
  Prod.mk.inj (ImageCatalog.unique ok.unique p.member q.member (p.name.symm.trans q.name))

theorem Destination.name (dest : Destination x c y t) : c.site.name = qualified (y,t) := by
  rw [qualified,dest.method]
  exact dest.binding.2.2.2

/-- Both fields come from the immutable caller literal. The digest
covers all bytes of the actual callee, including trailing zeros. -/
theorem Destination.bytes (dest : Destination x c y t) :
    CodeC10Header.part x.file.raw (CodeC10Literals.body x.file c.index + 1) 32 =
      NoritoChecksum.read (CallArtifact.code (NoritoChecksum.little y.file.size y.file.raw)) ∧
    CodeC10Header.part x.file.raw (CodeC10Literals.body x.file c.index + 34) 4 = c.ordinal ∧
    y.directory[c.ordinal]? = some t := by
  obtain ⟨_,_,_,_,_,digest,ordinal⟩ := dest.binding.2.1
  exact ⟨digest.trans (CodeDigest.exact y.file),ordinal,dest.ordinal⟩

theorem destination (bound : Bound x.file y.file (CodeDigest.hash y.file) c) :
    ∃ t, Destination x c y t := by
  have entry := bound.2.2.1
  rw [directory,List.getElem?_map] at entry
  obtain ⟨t,pos,eq⟩ := Option.map_eq_some_iff.mp entry
  exact ⟨t,bound,pos,(Prod.mk.inj eq).1,(Prod.mk.inj eq).2⟩

/-- Any subsequent trace for the selected name starts in the same
loaded file at the same root, even if the general trace hid both. -/
theorem linked (ok : Verified files bundle table)
    {s : State} {prior : List Nat}
    (choice : CodeC10Dispatch.Resolved files a x r s prior c)
    (name : b.name = c.site.name) (next : Location files b y t) :
    Destination x c y t := by
  obtain ⟨z,loaded,bound⟩ := choice.target
  obtain ⟨u,matchChild⟩ := destination bound
  have selected : Location files b z u :=
    ⟨loaded,List.mem_of_getElem? matchChild.ordinal,name.trans matchChild.name⟩
  obtain ⟨rfl,rfl⟩ := identify ok selected next
  exact matchChild

/-- The loaded file and root on each edge are indices of the recursive
trace. The host still has to select the receiver and honor the binding. -/
inductive Trace (files : List Loaded) (bundle : List Entry) (table : Table)
    (id : Nat) : Entry → Loaded → Root → Prop
  | localSite {a : Entry} {x : Loaded} {r : Root} {s : State} : Location files a x r →
      CodeC10Flow.Run (text x.file) (r.address / 4) s →
      op x.file s.pc = some (.syscall id) →
      Trace files bundle table id a x r
  | through {a b : Entry} {x : Loaded} {r : Root} {y : Loaded} {t : Root} {s : State} {prior : List Nat} {cs : List Call} {c : Call} :
      Visit files a x r s prior →
      ((x.file,x.directory),cs) ∈ (rows files).zip table →
      c ∈ cs → c.site.pc = s.pc → b ∈ bundle →
      Destination x c y t → Trace files bundle table id b y t →
      Trace files bundle table id a x r

theorem location (trace : Trace files bundle table id a x r) : Location files a x r := by
  cases trace with
  | localSite p _ _ => exact p
  | through visit _ _ _ _ _ _ => exact ⟨visit.loaded,visit.root,visit.entry⟩

theorem erase (trace : Trace files bundle table id a x r) : Executed files bundle table id a := by
  induction trace with
  | @localSite a x r s place run word =>
    refine .localSite ⟨x,place.loaded,r.method,r.address,?_,place.name,s,run,word⟩
    rw [directory]
    exact List.mem_map_of_mem place.root
  | through visit row listed pc mem dest next ih =>
    exact .through visit row listed pc mem ((location next).name.trans dest.name.symm) ih

theorem lift (ok : Verified files bundle table) (mem : a ∈ bundle)
    (trace : Executed files bundle table id a) :
    ∃ x r, Trace files bundle table id a x r := by
  induction trace with
  | localSite site =>
    obtain ⟨x,loaded,method,pc,entry,name,s,run,word⟩ := site.seen
    rw [directory] at entry
    obtain ⟨r,root,eq⟩ := List.mem_map.mp entry
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨x,r,.localSite ⟨loaded,root,name⟩ run word⟩
  | through visit row listed pc child name _ ih =>
    obtain ⟨y,t,next⟩ := ih child
    have choice := CodeC10Dispatch.resolve ok.dispatch mem visit row listed pc
    have dest := linked ok choice name (location next)
    exact ⟨_,_,.through visit row listed pc child dest next⟩

theorem exactTrace (ok : Verified files bundle table) (mem : a ∈ bundle)
    (p : Location files a x r) :
    Executed files bundle table id a ↔ Trace files bundle table id a x r := by
  refine ⟨?_,erase⟩
  intro tr
  obtain ⟨y,t,full⟩ := lift ok mem tr
  obtain ⟨rfl,rfl⟩ := identify ok p (location full)
  exact full

theorem restricted (ok : Verified files bundle table) (mem : a ∈ bundle)
    (trace : Trace files bundle table id a x r) :
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded :=
  CodeC10Dispatch.restricted ok.dispatch mem (erase trace)

theorem permission (ok : Verified files bundle table) (mem : a ∈ bundle) (action : Op)
    (trace : Trace files bundle table (number action) a x r) :
    CodeTrace.Permission bundle a action :=
  CodeC10Dispatch.permission ok.dispatch mem action (erase trace)

theorem readOnly (ok : Verified files bundle table) (mem : a ∈ bundle)
    (view : a.mutable = false) (action : Op) :
    ¬ Trace files bundle table (number action) a x r :=
  fun trace => CodeC10Dispatch.readOnly ok.dispatch mem view action (erase trace)

end SoraSwap.CodeC10Chain
