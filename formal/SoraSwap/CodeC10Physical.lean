/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Delivery
import SoraSwap.CodePhysical

/-!
Combine the C10 direct-write and nested-call certificates into the same
physical site index and service counts used by CodePhysical. Every word
position is covered independently of paths. A root mask for a caller
witnesses a path to *some* nested call in that file.
-/
namespace SoraSwap.CodeC10Physical
open AssetAccess (Entry)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table rows)
open CodeC10TargetRows (Call op register)
open CodeC10Image (File Root text subjects)
open CodeC10Control (instruction)
open CodeC10Entry (cards span title)
open CodeC10Catalog (book)
open CodeC10TargetFlow (History Sequential)
open CodeFlow (within need)
open CodePolicy (number)
open CodePublish (Direct)
open CodePhysical (Site Index sites totals)

def entries (f : File) (cs : List Call) : List Site :=
  ((book.filter fun c => c.owner == f.owner).map fun c => (c.pc,number c.op)) ++
    cs.map fun c => (c.site.pc,0xa9)

def index (files : List Loaded) (table : Table) : Index :=
  ((rows files).zip table).map fun p => (p.1.1.owner,entries p.1.1 p.2)

def roots (files : List Loaded) (table : Table) :=
  ((rows files).zip table).all fun p =>
    p.2.isEmpty || p.1.2.any fun r => within (need 0xa9) r.mask

def Has (x : Loaded) (pc id : Nat) :=
  pc < (text x.file).size ∧ instruction (text x.file) pc = .host id ∧ id ∈ subjects

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x : Loaded} {cs : List Call} {pc id : Nat} {name : String}

theorem decoded (hit : Has x pc id) : op x.file pc = some (.syscall id) := by
  have seen := hit.2.1
  rw [CodeC10Control.instruction,CodeImage.fetch_eq] at seen
  exact CodeC10Control.syscalls.mp seen

theorem word (hit : Has x pc id) : CodeC10Image.raw x.file pc = 0x60000000 + id :=
  (CodeC10Image.restricted x.proof hit.1 (decoded hit)).2.2

theorem row_iff (ok : CodeC10Delivery.Verified files bundle table) (mem : x ∈ files)
    (row : ((x.file,x.directory),cs) ∈ (rows files).zip table) :
    (pc,id) ∈ entries x.file cs ↔ Has x pc id := by
  obtain ⟨m,checked⟩ := CodeC10Entry.find ok.writers.checked mem
  have proof := CodeC10Dispatch.lookup ok.chain.dispatch.targets row
  change (pc,id) ∈ CodeC10Entry.sites x ++ cs.map (fun c => (c.site.pc,0xa9)) ↔ _
  rw [List.mem_append,CodeC10Entry.sites,List.mem_map,List.mem_map]
  constructor
  · rintro (⟨c,card,eq⟩ | ⟨c,listed,eq⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have packet := (checked.operands c card).2.1
      exact ⟨packet.bounds.2,packet.host,by cases c.op <;> decide⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,bound,_⟩ := proof.exact c listed
      obtain ⟨_,live,_,_,_,_,_,call⟩ := bound.1
      exact ⟨live,CodeC10Targets.host call,by decide⟩
  · intro hit
    by_cases call : id = 0xa9
    · subst id
      obtain ⟨c,listed,eq⟩ := proof.complete pc hit.1 (decoded hit)
      exact .inr ⟨c,listed,Prod.ext eq rfl⟩
    · have direct : Direct id := by
        have known := hit.2.2
        simp [CodeImage.subjects,call] at known
        exact known
      obtain ⟨c,card,owns,atPC,same⟩ :=
        (CodeC10Entry.physical checked direct).mp ⟨hit.1,hit.2.1⟩
      exact .inl ⟨c,CodeC10Entry.member.mpr ⟨card,owns⟩,Prod.ext atPC same⟩

theorem physical (ok : CodeC10Delivery.Verified files bundle table) :
    (name,pc,id) ∈ sites (index files table) ↔
      ∃ y ∈ files, y.file.owner = name ∧ Has y pc id := by
  rw [CodePhysical.sites,List.mem_flatMap]
  constructor
  · rintro ⟨pair,listed,hit⟩
    obtain ⟨⟨⟨f,rs⟩,calls⟩,row,rfl⟩ := List.mem_map.mp listed
    obtain ⟨y,mem,eq⟩ := List.mem_map.mp (List.of_mem_zip row).1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨⟨i,j⟩,site,atPC⟩ := List.mem_map.mp hit
    obtain ⟨owner,rest⟩ := Prod.mk.inj atPC
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    exact ⟨y,mem,owner,(row_iff ok mem row).mp site⟩
  · rintro ⟨y,mem,rfl,hit⟩
    have found : (y.file,y.directory) ∈ rows files := List.mem_map_of_mem mem
    obtain ⟨calls,row⟩ := CodeC10Dispatch.indexed ok.chain.dispatch.targets found
    exact ⟨(y.file.owner,entries y.file calls),List.mem_map_of_mem row,
      List.mem_map.mpr ⟨(pc,id),(row_iff ok mem row).mpr hit,rfl⟩⟩

/-- The root check is per file. The certified path may lead to a different
    nested site than the one at the given PC. -/
theorem root (ok : CodeC10Delivery.Verified files bundle table)
    (masks : roots files table = true) (mem : x ∈ files) (hit : Has x pc 0xa9) :
    ∃ r ∈ x.directory, within (need 0xa9) r.mask = true ∧
      CodeC10Flow.Possible (text x.file) (r.address / 4) 0xa9 := by
  have found : (x.file,x.directory) ∈ rows files := List.mem_map_of_mem mem
  obtain ⟨calls,row⟩ := CodeC10Dispatch.indexed ok.chain.dispatch.targets found
  have proof := CodeC10Dispatch.lookup ok.chain.dispatch.targets row
  obtain ⟨c,listed,_⟩ := proof.complete pc hit.1 (decoded hit)
  have yes := List.all_eq_true.mp masks _ row
  simp only [Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true] at yes
  rcases yes with empty | ⟨r,entry,mask⟩
  · simp [empty] at listed
  · exact ⟨r,entry,mask,((x.proof.all r entry).paths 0xa9 (by decide)).mpr mask⟩

def Bound (files : List Loaded) (table : Table) (x : Loaded) (pc : Nat) :=
  ∃ calls, ((x.file,x.directory),calls) ∈ (rows files).zip table ∧
    ∃ c ∈ calls, c.site.pc = pc ∧
      (∀ d ∈ calls, d.site.pc = pc → d = c) ∧
      (∀ initial, register x.file pc initial = some c.index) ∧
      ∃ y ∈ files, ∃ t ∈ y.directory, CodeC10Chain.Destination x c y t

theorem bound (ok : CodeC10Delivery.Verified files bundle table) (mem : x ∈ files)
    (hit : Has x pc 0xa9) : Bound files table x pc := by
  have found : (x.file,x.directory) ∈ rows files := List.mem_map_of_mem mem
  obtain ⟨calls,row⟩ := CodeC10Dispatch.indexed ok.chain.dispatch.targets found
  have proof := CodeC10Dispatch.lookup ok.chain.dispatch.targets row
  obtain ⟨c,listed,rfl⟩ := proof.complete pc hit.1 (decoded hit)
  obtain ⟨f,child,_,link,selected⟩ := proof.exact c listed
  obtain ⟨y,loaded,rfl⟩ := List.mem_map.mp child
  obtain ⟨t,dest⟩ := CodeC10Chain.destination (x := x) (y := y) link
  exact ⟨calls,row,c,listed,rfl,fun _ present same =>
    ImageCatalog.unique proof.unique present listed same,selected,y,loaded,t,
    List.mem_of_getElem? dest.ordinal,dest⟩

def Prepared (x : Loaded) (pc id : Nat) :=
  ∃ c ∈ book, c.owner = x.file.owner ∧ c.pc = pc ∧ number c.op = id ∧
    (∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write) ∧
    CodeC10Origin.Selected x.file c ∧ CodeC10Publish.Verified x.file pc id ∧
    ∀ r ∈ x.directory, ∀ (s : CodeFlow.State) prior, s.pc = pc →
      History (text x.file) (r.address / 4) s prior →
      Sequential (text x.file) (r.address / 4) pc (span c) prior ∧
      CodeLocal.Calls x.file.owner (title x r) c.name

theorem prepared (ok : CodeC10Delivery.Verified files bundle table) (mem : x ∈ files)
    (direct : Direct id) (hit : Has x pc id) : Prepared x pc id := by
  obtain ⟨m,checked⟩ := CodeC10Entry.find ok.writers.checked mem
  obtain ⟨c,card,owns,rfl,rfl⟩ :=
    (CodeC10Entry.physical checked direct).mp ⟨hit.1,hit.2.1⟩
  have here := CodeC10Entry.member.mpr ⟨card,owns⟩
  obtain ⟨selection,frame,_⟩ := checked.operands c here
  exact ⟨c,card,owns,rfl,rfl,CodeC10Catalog.source card,selection,frame,
    fun _ entry _ _ atPC path => CodeC10Entry.through checked entry path here atPC⟩

structure Result (files : List Loaded) (bundle : List Entry) (table : Table)
    (rs : Index) (counts : List Nat) : Prop where
  execution : CodeC10Delivery.Verified files bundle table
  unique : ((sites rs).map (fun s => (s.1,s.2.1))).Nodup
  counted : totals rs = counts
  exact : ∀ name pc id, (name,pc,id) ∈ sites rs ↔
    ∃ y ∈ files, y.file.owner = name ∧ Has y pc id
  roots : ∀ x ∈ files, ∀ pc, Has x pc 0xa9 →
    ∃ r ∈ x.directory, within (need 0xa9) r.mask = true ∧
      CodeC10Flow.Possible (text x.file) (r.address / 4) 0xa9
  calls : ∀ x ∈ files, ∀ pc, Has x pc 0xa9 → Bound files table x pc
  direct : ∀ x ∈ files, ∀ pc id, Direct id → Has x pc id → Prepared x pc id

theorem verified {counts : List Nat} (ok : CodeC10Delivery.Verified files bundle table)
    (masks : roots files table = true)
    (nd : ((sites (index files table)).map (fun s => (s.1,s.2.1))).Nodup)
    (sizes : totals (index files table) = counts) :
    Result files bundle table (index files table) counts :=
  ⟨ok,nd,sizes,fun _ _ _ => physical ok,fun _ mem _ => root ok masks mem,
    fun _ mem _ => bound ok mem,fun _ mem _ _ => prepared ok mem⟩

end SoraSwap.CodeC10Physical
