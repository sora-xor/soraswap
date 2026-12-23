/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Gate

/-!
Pair each parent in a retained authority trail with a reached nested
instruction. The checker reads only owner, method and instruction PC
from each capture. The path and fetch premises belong to the capture.
The destination and its binding bytes follow from the checked table.
-/
namespace SoraSwap.NativeC10Route
open AssetAccess (Entry)
open CodeC10Policy (Loaded)
open CodeC10Image (Root text)
open CodeC10Dispatch (Table rows Visit Resolved)
open CodeC10TargetRows (Call op)
open CodeC10Chain (Location Destination Trace)
open CodeC10Delivery (Path)
open CodeC10Events (Event Valid)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Stamp)
open NativeC10Identity (Catalog World Snapshot Live)
open NativeC10Authority (Invocation path)
open NativeC10Selection (endpoint method Selected)
open NativeC10Gate (Identified)
open NativeC10Chain (Linked)
open Iroha (AccountId)

structure Site where
  owner : String
  selector : String
  pc : Nat

def Site.name (h : Site) := h.owner ++ "." ++ h.selector

structure Reached (files : List Loaded) (h : Site) : Prop where
  capture : ∃ x ∈ files, ∃ r ∈ x.directory, ∃ s prior,
    x.file.owner = h.owner ∧ r.method = h.selector ∧
    CodeC10TargetFlow.History (text x.file) (r.address / 4) s prior ∧
    s.pc = h.pc ∧ op x.file s.pc = some (.syscall 0xa9)

def hit (h : Site) (name : Option String) (cs : List Call) : Bool :=
  ((cs.filter fun c => c.site.pc == h.pc).map fun c => some c.site.name) == [name]

def target (files : List Loaded) (table : Table) (h : Site) (name : Option String) :=
  let selected := ((rows files).zip table).filter fun p => p.1.1.owner == h.owner
  !selected.isEmpty && selected.all fun p => hit h name p.2

def check (files : List Loaded) (table : Table) (w : World) :
    List Snapshot → List Site → Bool
  | [_],[] => true
  | a :: b :: rest,h :: hs =>
    decide (endpoint w a = some h.name) &&
      target files table h (endpoint w b) && check files table w (b :: rest) hs
  | _,_ => false

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x y : Loaded} {r t : Root} {h : Site} {a b : Entry} {cs : List Call} {c : Call}
  {catalog : Catalog} {w : World} {u z : Snapshot} {nested : Bool}
  {caller subject : AccountId} {event : Event Word String}

theorem lookup (pass : target files table h (some b.name) = true)
    (owner : x.file.owner = h.owner) (row : ((x.file,x.directory),cs) ∈ (rows files).zip table)
    (listed : c ∈ cs) (pc : c.site.pc = h.pc) : b.name = c.site.name := by
  simp only [target,Bool.and_eq_true,List.all_eq_true] at pass
  have found := pass.2 _ (List.mem_filter.mpr ⟨row,by simp [owner]⟩)
  simp only [hit,beq_iff_eq] at found
  have mem : some c.site.name ∈ [some b.name] := by
    rw [← found]
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨listed,by simp [pc]⟩,rfl⟩
  exact (Option.some.inj (List.mem_singleton.mp mem)).symm

theorem bound (ok : CodeC10Chain.Verified files bundle table)
    (sel : Selected catalog files bundle w u a) (loc : Location files a x r) :
    ∃ row ∈ catalog, CodeC10Selectors.Linked catalog row x r a ∧
      w.manifest u.address u.code = some x.file.owner ∧ u.entry = r.method ∧
      ∀ n, u.auth = .permission n →
        CodeC10Selectors.InstanceScope (CodeC10Image.header x.file) n ∧
          NativeC10Grants.Granted w.grants u.caller (.instanceGrant u.address n) := by
  obtain ⟨_,_,_,row,member,y,image,t,root,link,name,entry,perms⟩ := sel
  have other : Location files a y t := ⟨image,root,link.checked.named⟩
  obtain ⟨rfl,rfl⟩ := CodeC10Chain.identify ok loc other
  exact ⟨row,member,link,by rw [← link.contract]; exact name,entry.trans link.selector,perms⟩

/-- Each captured call ties the live parent and child to two exact
local roots. The destination includes the literal digest and ordinal. -/
structure Edge (files : List Loaded) (bundle : List Entry) (table : Table)
    (catalog : Catalog) (w : World) (u z : Snapshot) (h : Site) : Prop where
  evidence : ∃ a b x r y t s prior cs c,
    Selected catalog files bundle w u a ∧ Selected catalog files bundle w z b ∧
    Location files b y t ∧ Visit files a x r s prior ∧ x.file.owner = h.owner ∧
    r.method = h.selector ∧ ((x.file,x.directory),cs) ∈ (rows files).zip table ∧
    c ∈ cs ∧ c.site.pc = s.pc ∧ s.pc = h.pc ∧ b.name = c.site.name ∧
    Resolved files a x r s prior c ∧ Destination x c y t

inductive Edges (files : List Loaded) (bundle : List Entry) (table : Table)
    (catalog : Catalog) (w : World) : List Snapshot → List Site → Prop
  | nil (u : Snapshot) : Edges files bundle table catalog w [u] []
  | cons {u z : Snapshot} {rest : List Snapshot} {h : Site} {hs : List Site} : Edge files bundle table catalog w u z h →
      Edges files bundle table catalog w (z :: rest) hs →
      Edges files bundle table catalog w (u :: z :: rest) (h :: hs)

variable {hs : List Site} {rest : List Snapshot}

structure Proven (files : List Loaded) (bundle : List Entry) (table : Table)
    (catalog : Catalog) (w : World) (u : Snapshot) (rest : List Snapshot)
    (hs : List Site) (event : Event Word String) (a : Entry) (x : Loaded) (r : Root) : Prop where
  here : Selected catalog files bundle w u a
  place : Location files a x r
  path : ∃ b ∈ bundle, Path files bundle table a x r b event.image event.entry ∧
    Location files b event.image event.entry
  trace : Trace files bundle table (CodePolicy.number event.card.op) a x r
  edges : Edges files bundle table catalog w (u :: rest) hs
  length : hs.length = rest.length

theorem follow (ok : CodeC10Chain.Verified files bundle table)
    (selectors : CodeC10Selectors.Verified files bundle catalog)
    (valid : Valid files event)
    (linked : Linked catalog w nested caller (u :: rest) subject)
    (last : ∀ pre leaf, u :: rest = pre ++ [leaf] → endpoint w leaf = some (method event))
    (seen : ∀ h ∈ hs, Reached files h)
    (pass : check files table w (u :: rest) hs = true) :
    ∃ a x r, Proven files bundle table catalog w u rest hs event a x r := by
  induction rest generalizing u nested caller hs with
  | nil =>
    cases hs with
    | cons => simp [check] at pass
    | nil =>
      have live := linked.final (xs := []) (x := u)
      obtain ⟨a,sel,matched,_⟩ :=
        NativeC10Selection.writer selectors valid live (last [] u rfl)
      have loc : Location files a event.image event.entry := ⟨valid.file,valid.root,matched.named⟩
      have fetched := CodeC10Control.syscalls.mp valid.fetched
      rw [CodeImage.fetch_eq] at fetched
      exact ⟨a,event.image,event.entry,sel,loc,⟨a,sel.1,.here loc,loc⟩,
        .localSite loc (CodeC10TargetFlow.run valid.path) fetched,.nil _,rfl⟩
  | cons z rest ih =>
    cases hs with
    | nil => simp [check] at pass
    | cons h hs =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at pass
      cases linked with
      | next _ live tail =>
        obtain ⟨b,y,t,child⟩ := ih tail
          (fun pre leaf eq => last (u :: pre) leaf (by simp [eq]))
          (fun p m => seen p (List.mem_cons_of_mem _ m)) pass.2
        obtain ⟨a,sel⟩ := NativeC10Selection.selected selectors live
        obtain ⟨x,image,r,root,s,prior,owner,entry,history,pc,fetch⟩ :=
          (seen h List.mem_cons_self).capture
        have name := Option.some.inj (sel.2.1.symm.trans pass.1.1)
        have visit : Visit files a x r s prior :=
          ⟨image,root,by rw [owner,entry]; exact name,history,fetch⟩
        obtain ⟨cs,row,c,listed,atPC,resolved,_⟩ :=
          CodeC10Dispatch.available ok.dispatch sel.1 visit
        have targetOK := pass.1.2
        rw [child.here.2.1] at targetOK
        have destName := lookup targetOK owner row listed (atPC.trans pc)
        have dest := CodeC10Chain.linked ok resolved destName child.place
        obtain ⟨e,source,path,loc⟩ := child.path
        have edge : Edge files bundle table catalog w u z h :=
          ⟨a,b,x,r,y,t,s,prior,cs,c,sel,child.here,child.place,visit,owner,entry,row,
            listed,atPC,pc,destName,resolved,dest⟩
        exact ⟨a,x,r,sel,⟨image,root,visit.entry⟩,
          ⟨e,source,.more visit row listed atPC child.here.1 dest path,loc⟩,
          .through visit row listed atPC child.here.1 dest child.trace,
          .cons edge child.edges,by simp [child.length]⟩

theorem Edge.bytes (ok : CodeC10Chain.Verified files bundle table)
    (e : Edge files bundle table catalog w u z h) :
    ∃ x ∈ files, ∃ y ∈ files, ∃ t c,
      w.manifest u.address u.code = some x.file.owner ∧ u.entry = h.selector ∧
      w.manifest z.address z.code = some y.file.owner ∧ z.entry = t.method ∧
      c.site.pc = h.pc ∧ Destination x c y t ∧
      CodeC10Header.part x.file.raw (CodeC10Literals.body x.file c.index + 1) 32 =
        NoritoChecksum.read (CallArtifact.code (NoritoChecksum.little y.file.size y.file.raw)) ∧
      CodeC10Header.part x.file.raw (CodeC10Literals.body x.file c.index + 34) 4 = c.ordinal ∧
      y.directory[c.ordinal]? = some t := by
  obtain ⟨a,b,x,r,y,t,s,_,_,c,parent,child,loc,visit,_,method,_,_,atPC,pc,_,_,dest⟩ := e.evidence
  have p : Location files a x r := ⟨visit.loaded,visit.root,visit.entry⟩
  obtain ⟨_,_,_,image,entry,_⟩ := bound ok parent p
  obtain ⟨_,_,_,image',entry',_⟩ := bound ok child loc
  exact ⟨x,visit.loaded,y,loc.loaded,t,c,image,entry.trans method,image',entry',
    atPC.trans pc,dest,dest.bytes⟩

def gate (files : List Loaded) (table : Table) (i : Invocation) (captures : List (List Site)) :
    NativeC10Live.Gate := fun j w s =>
  captures[j]?.any fun sites => (path i s).any fun trail => check files table w trail sites

variable {i : Invocation} {s : Stamp} {captures : List (List Site)} {j : Nat}

theorem identified (ok : CodeC10Chain.Verified files bundle table)
    (selectors : CodeC10Selectors.Verified files bundle i.catalog) (valid : Valid files event)
    (auth : Identified i s w event) (capture : captures[j]? = some hs)
    (seen : ∀ h ∈ hs, Reached files h) (pass : gate files table i captures j w s = true) :
    ∃ rest a x r, path i s = some (i.root :: rest) ∧
      Proven files bundle table i.catalog w i.root rest hs event a x r ∧
      CodeTrace.Permission bundle a event.card.op := by
  simp only [gate,capture,Option.any_some,Option.any_eq_true] at pass
  obtain ⟨trail,found,checked⟩ := pass
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp (NativeC10Authority.resolved.mp found).root
  obtain ⟨a,x,r,proof⟩ := follow ok selectors valid (auth.authorized.linked found)
    (fun pre leaf eq => auth.final pre leaf (by rw [found,eq])) seen checked
  exact ⟨tail,a,x,r,found,proof,CodeC10Chain.permission ok proof.here.1 _ proof.trace⟩

end SoraSwap.NativeC10Route
