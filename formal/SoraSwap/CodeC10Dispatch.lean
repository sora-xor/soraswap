/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Trace
import SoraSwap.CodeC10Targets

/-! Push the permission theorem through the checked C10 binding at
each nested site. A trace chooses a listed call at the reached PC.
Membership of the callee in the caller's source plan is derived. -/
namespace SoraSwap.CodeC10Dispatch
open AssetAccess (Entry Op)
open CodeC10Policy (Loaded)
open CodeC10TargetRows (Call Bound names register op)
open CodeC10TargetFlow (History Sequential)
open CodeC10Image (File Root text header)
open CodeFlow (State)
open CodeC10Targets (All)
open CodeC10Trace (Fetch Invoked)
open CodePolicy (number)

abbrev Table := List (List Call)

def rows (files : List Loaded) := files.map fun x => (x.file,x.directory)

structure Verified (files : List Loaded) (bundle : List Entry) (table : Table) : Prop where
  policy : CodeC10Trace.Result files bundle
  targets : All (files.map (·.file)) bundle (rows files) table

variable {files : List Loaded} {bundle : List Entry} {table : Table}
  {x : Loaded} {r : Root} {a b : Entry} {s : State} {prior : List Nat}
  {cs : List Call} {c : Call} {id : Nat}

theorem lookup {catalog : List File} {dirs : List (File × List Root)}
    {f : File} {rs : List Root} (ok : All catalog bundle dirs table)
    (hit : ((f,rs),cs) ∈ dirs.zip table) :
    CodeC10Targets.Result catalog bundle f rs cs := by
  induction dirs generalizing table with
  | nil => simp at hit
  | cons pair rest ih =>
    obtain ⟨g,ss⟩ := pair
    cases table with
    | nil => simp at hit
    | cons head tail =>
      rw [All] at ok
      simp only [List.zip_cons_cons,List.mem_cons] at hit
      rcases hit with eq|more
      · cases eq
        exact ok.1
      exact ih ok.2 more

structure Visit (files : List Loaded) (a : Entry) (x : Loaded) (r : Root)
    (s : State) (prior : List Nat) : Prop where
  loaded : x ∈ files
  root : r ∈ x.directory
  entry : a.name = x.file.owner ++ "." ++ r.method
  path : History (text x.file) (r.address / 4) s prior
  nested : op x.file s.pc = some (.syscall 0xa9)

theorem fetch (visit : Visit files a x r s prior) : Fetch files a.name 0xa9 := by
  have fixed := x.proof.valid
  simp only [CodeC10Image.layout,Bool.and_eq_true] at fixed
  have decoded := (CodeC10Header.checked (CodeC10Header.extent fixed.1.2).1).1
  refine ⟨x,visit.loaded,r.method,r.address,?_,visit.entry,s,CodeC10TargetFlow.run visit.path,
    visit.nested⟩
  rw [Option.some.inj (decoded.symm.trans x.proof.directory)]
  exact List.mem_map_of_mem visit.root

structure Resolved (files : List Loaded) (a : Entry) (x : Loaded) (r : Root)
    (s : State) (prior : List Nat) (c : Call) : Prop where
  edge : c.site.name ∈ names a
  sequence : Sequential (text x.file) (r.address / 4) s.pc 5 prior
  literal : ∀ initial, register x.file s.pc initial = some c.index
  target : ∃ y ∈ files, Bound x.file y.file (CodeDigest.hash y.file) c

theorem resolve (ok : Verified files bundle table) (mem : a ∈ bundle)
    (visit : Visit files a x r s prior)
    (row : ((x.file,x.directory),cs) ∈ (rows files).zip table)
    (listed : c ∈ cs) (pc : c.site.pc = s.pc) : Resolved files a x r s prior c := by
  have proof := lookup ok.targets row
  have root := x.proof.all _ visit.root
  have live := (root.execution _ (CodeC10TargetFlow.run visit.path)).1
  obtain ⟨straight,e,member,entry,d,found,atPC,permitted⟩ :=
    proof.executed r visit.root root.live s prior visit.path live visit.nested
  have same := ImageCatalog.unique ok.policy.reviewed.names member mem (entry.trans visit.entry.symm)
  subst e
  have site := ImageCatalog.unique proof.unique found listed (atPC.trans pc.symm)
  subst d
  obtain ⟨f,inside,_,bound,value⟩ := proof.exact c listed
  obtain ⟨y,loaded,rfl⟩ := List.mem_map.mp inside
  exact ⟨permitted,straight,by rw [← pc]; exact value,⟨y,loaded,bound⟩⟩

/-- The host is assumed to dispatch the binding selected by the
instruction sequence. No source-import membership appears in the trace. -/
inductive Executed (files : List Loaded) (bundle : List Entry) (table : Table)
    (id : Nat) : Entry → Prop
  | localSite {e} : Fetch files e.name id → Executed files bundle table id e
  | through {a b : Entry} {x : Loaded} {r : Root} {s : State} {prior : List Nat}
      {cs : List Call} {c : Call} : Visit files a x r s prior →
      ((x.file,x.directory),cs) ∈ (rows files).zip table →
      c ∈ cs → c.site.pc = s.pc → b ∈ bundle → b.name = c.site.name →
      Executed files bundle table id b → Executed files bundle table id a

theorem invoked (ok : Verified files bundle table) (mem : a ∈ bundle)
    (trace : Executed files bundle table id a) : Invoked files bundle id a := by
  induction trace with
  | localSite site => exact .localCall site
  | through visit row listed pc child name _ ih =>
    exact .nested (fetch visit) child (name.symm ▸ (resolve ok mem visit row listed pc).edge) (ih child)

theorem restricted (ok : Verified files bundle table) (mem : a ∈ bundle)
    (trace : Executed files bundle table id a) :
    id ∈ CodeFlow.services ∧ id ∉ CodeDispatch.excluded :=
  ok.policy.restricted _ mem _ (invoked ok mem trace)

theorem permission (ok : Verified files bundle table) (mem : a ∈ bundle) (action : Op)
    (trace : Executed files bundle table (number action) a) :
    CodeTrace.Permission bundle a action :=
  ok.policy.permitted _ mem _ (invoked ok mem trace)

theorem readOnly (ok : Verified files bundle table) (mem : a ∈ bundle)
    (view : a.mutable = false) (action : Op) :
    ¬ Executed files bundle table (number action) a :=
  fun trace => ok.policy.readOnly _ mem view action (invoked ok mem trace)

/-- Every reached nested site has a checked destination. The trace
premise about the selected table row cannot be avoided by omitting a
caller from the certificate. -/
theorem indexed {catalog : List File} {dirs : List (File × List Root)}
    {f : File} {rs : List Root} (ok : All catalog bundle dirs table)
    (hit : (f,rs) ∈ dirs) :
    ∃ cs, ((f,rs),cs) ∈ dirs.zip table := by
  induction dirs generalizing table with
  | nil => contradiction
  | cons pair rest ih =>
    obtain ⟨g,ss⟩ := pair
    cases table with
    | nil => contradiction
    | cons head tail =>
      rw [All] at ok
      rw [List.zip_cons_cons]
      rcases List.mem_cons.mp hit with eq|more
      · cases eq
        exact ⟨head,List.mem_cons_self⟩
      obtain ⟨cs,member⟩ := ih ok.2 more
      exact ⟨cs,List.mem_cons_of_mem _ member⟩

theorem available (ok : Verified files bundle table) (mem : a ∈ bundle)
    (visit : Visit files a x r s prior) :
    ∃ cs, ((x.file,x.directory),cs) ∈ (rows files).zip table ∧
      ∃ c ∈ cs, c.site.pc = s.pc ∧ Resolved files a x r s prior c ∧
      ∀ d ∈ cs, d.site.pc = s.pc → d = c := by
  have hit : (x.file,x.directory) ∈ rows files := List.mem_map_of_mem visit.loaded
  obtain ⟨cs,row⟩ := indexed ok.targets hit
  have proof := lookup ok.targets row
  have root := x.proof.all _ visit.root
  have live := (root.execution _ (CodeC10TargetFlow.run visit.path)).1
  obtain ⟨c,listed,pc⟩ := proof.complete _ live visit.nested
  exact ⟨cs,row,c,listed,pc,resolve ok mem visit row listed pc,fun _ d h =>
    ImageCatalog.unique proof.unique d listed (h.trans pc.symm)⟩

theorem checked (policy : CodeC10Trace.Result files bundle)
    (targets : All (files.map (·.file)) bundle
      (files.map (fun x => (x.file,x.directory))) table) : Verified files bundle table :=
  ⟨policy,targets⟩

end SoraSwap.CodeC10Dispatch
