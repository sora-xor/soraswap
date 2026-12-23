/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuestCalls

/-! In a successful synchronous invocation each dispatch consumes exactly
one completed child, even when that child issues no asset instructions.
Expand the child at that ordinal and resume the parent after its effects.
The supplied invocation tree describes host choices. Every nonempty
dispatch path is checked against the compiled target table. -/
namespace SoraSwap.CodeC10GuestTree
open CodeC10GuestCalls (Invocation Site Origin place Active active)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestAssets (At Route)
open CodeC10Policy (Loaded)
open CodeC10Chain (Location)
open CodeC10Dispatch (Table rows)
open CodeC10TargetRows (Call)
open CodeC10Guest (State current)
open CodePolicy (number)
open AssetAccess (Entry Op)

inductive Tree where
  | node (invocation : Invocation) (children : List Tree)

structure Principal where
  callers : List Site
  site : Site

def descend (caller : Site) (p : Principal) : Principal :=
  ⟨caller::p.callers,p.site⟩

def Edge (files : List Loaded) (table : Table) (j : Invocation) (v : Occurrence) (k : Invocation) :=
  ∃ cs c, ((j.image.file,j.image.directory),cs) ∈ (rows files).zip table ∧
    c ∈ cs ∧ c.site.pc = (place j v).pc ∧ k.source.name = c.site.name

/-- No constructor admits a skipped write, a skipped dispatch, an extra
child, or an additional principal effect. Each event retains its stack. -/
inductive Weave (files : List Loaded) (bundle : List Entry) (table : Table) :
    Invocation → List Occurrence → List Tree → List Principal → Prop where
  | nil {j} : Weave files bundle table j [] [] []
  | write {j v vs children ps} (op : Op) :
      v.id = number op → Weave files bundle table j vs children ps →
      Weave files bundle table j (v::vs) children (⟨[],place j v⟩::ps)
  | call {j v vs children ps k sub ys ts} :
      v.id = 0xa9 → Edge files table j v k → Origin files bundle k →
      k.calls = some ys → Weave files bundle table k ys sub ts →
      Weave files bundle table j vs children ps →
      Weave files bundle table j (v::vs) (.node k sub::children)
        (ts.map (descend (place j v)) ++ ps)

def Closed (files : List Loaded) (bundle : List Entry) (table : Table)
    (j : Invocation) (children : List Tree) (ps : List Principal) :=
  Origin files bundle j ∧ ∃ vs, j.calls = some vs ∧ Weave files bundle table j vs children ps

variable {files : List Loaded} {bundle : List Entry} {table : Table} {j : Invocation}
  {vs : List Occurrence} {children : List Tree} {ps qs : List Principal} {p : Principal}

theorem distinct (op : Op) : number op ≠ 0xa9 := by cases op <;> decide

theorem Weave.unique (first : Weave files bundle table j vs children ps)
    (second : Weave files bundle table j vs children qs) : ps = qs := by
  induction first generalizing qs with
  | nil => cases second; rfl
  | write op h _ ih =>
    cases second with
    | write _ _ other => rw [ih other]
    | call eq _ _ _ _ _ => exact False.elim (distinct op (h.symm.trans eq))
  | call eq _ _ done _ _ sub tail =>
    cases second with
    | write op h _ => exact False.elim (distinct op (h.symm.trans eq))
    | call _ _ _ seen child rest =>
      cases Option.some.inj (done.symm.trans seen)
      rw [sub child,tail rest]

theorem unique (first : Closed files bundle table j children ps)
    (second : Closed files bundle table j children qs) : ps = qs := by
  obtain ⟨_,_,pass,left⟩ := first
  obtain ⟨_,_,done,right⟩ := second
  cases Option.some.inj (pass.symm.trans done)
  exact left.unique right

theorem count (ok : Weave files bundle table j vs children ps) :
    children.length = (vs.filter (fun v => v.id == 0xa9)).length := by
  induction ok with
  | nil => rfl
  | write op h _ ih => simp [h,distinct op,ih]
  | call h _ _ _ _ _ _ ih => simp [h,ih]

/-- Even if a delegated write has exactly the same operand values as
a direct one, the list of callers distinguishes them. -/
theorem directs (ok : Weave files bundle table j vs children ps) :
    (ps.filter (fun p => p.callers.isEmpty)).map Principal.site =
      (vs.filter (fun v => v.id != 0xa9)).map (place j) := by
  induction ok with
  | nil => rfl
  | write op h _ ih => simp [h,distinct op,ih]
  | call h _ _ _ _ _ _ ih =>
    simp [List.filter_map,Function.comp_def,descend,h,ih]

def Dispatch (files : List Loaded) (p : Site) :=
  p.image ∈ files ∧ p.root ∈ p.image.directory ∧ Active p ∧ p.visit.id = 0xa9

def Reached (files : List Loaded) (bundle : List Entry) (table : Table)
    (j : Invocation) (p : Principal) :=
  (∀ q ∈ p.callers, Dispatch files q) ∧
  ∃ e op s, e ∈ bundle ∧ Location files e p.site.image p.site.root ∧
    p.site.visit.id = number op ∧ p.site.visit.trail = s.trail ∧
    p.site.visit.regs = current s ∧ p.site.visit.ordinal = s.ordinal ∧
    Route files bundle table (number op) s j.source j.image j.root e p.site.image p.site.root

theorem Weave.reached (ok : Weave files bundle table j vs children ps)
    (origin : Origin files bundle j) (ran : ∀ v ∈ vs, Active (place j v)) (mem : p ∈ ps) :
    Reached files bundle table j p := by
  induction ok generalizing p with
  | nil => contradiction
  | @write j v vs children ps op id _ ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · obtain ⟨s,hit,t,b,n⟩ := ran v List.mem_cons_self
      change At j.image j.root s v.id at hit
      rw [id] at hit
      exact ⟨by simp, j.source,op,s,origin.member,origin.location,id,t,b,n,
        .here origin.location hit⟩
    exact ih origin (fun _ h => ran _ (List.mem_cons_of_mem _ h)) tail
  | @call j v vs children ps k sub ys ts id edge child done _ _ left right =>
    rcases List.mem_append.mp mem with prior|tail
    · obtain ⟨q,inside,rfl⟩ := List.mem_map.mp prior
      obtain ⟨calls,e,op,s,emem,here,key,t,b,n,route⟩ :=
        left child (fun _ h => active done h) inside
      have started := ran v List.mem_cons_self
      obtain ⟨caller,hit,atPc,_,_⟩ := started
      change At j.image j.root caller v.id at hit
      rw [id] at hit
      obtain ⟨cs,c,row,listed,pc,name⟩ := edge
      rw [Site.pc,atPc] at pc
      refine ⟨?_,e,op,s,emem,here,key,t,b,n,
        .more origin.location hit row listed pc child.member name route⟩
      intro z member
      rcases List.mem_cons.mp member with rfl|more
      · exact ⟨origin.location.loaded,origin.location.root,ran v List.mem_cons_self,id⟩
      exact calls z more
    exact right origin (fun _ h => ran _ (List.mem_cons_of_mem _ h)) tail

theorem reached (ok : Closed files bundle table j children ps) (mem : p ∈ ps) :
    Reached files bundle table j p := by
  obtain ⟨origin,_,done,proof⟩ := ok
  exact proof.reached origin (fun _ h => active done h) mem

theorem authorized (audit : CodeC10ByteAudit.Checked files bundle table)
    (ok : Closed files bundle table j children ps) (mem : p ∈ ps) :
    ∃ op card, p.site.visit.id = number op ∧ CodeTrace.Permission bundle j.source op ∧
      CodeC10ByteAssets.Write files table p.site.image p.site.root p.site.visit.trail op card := by
  obtain ⟨_,_,op,s,_,_,eq,t,_,_,path⟩ := reached ok mem
  obtain ⟨allow,_,_,card,write⟩ := CodeC10GuestAssets.authorized audit ok.1.member path
  exact ⟨op,card,eq,allow,by rw [t]; exact write⟩

theorem readOnly (audit : CodeC10ByteAudit.Checked files bundle table)
    (ok : Closed files bundle table j children ps) (view : j.source.mutable = false) :
    ps = [] := by
  cases ps with
  | nil => rfl
  | cons p tail =>
    obtain ⟨_,_,_,perm,_⟩ := authorized audit ok (List.mem_cons_self (a := p))
    have changed := perm.mutable
    simp [view] at changed

def dispatches (vs : List Occurrence) := vs.filter (fun v => v.id == 0xa9)

/-- All children are bound, including any subtrees with an empty journal. -/
inductive Bound : Invocation → List Occurrence → List Tree → Prop where
  | nil {j : Invocation} : Bound j [] []
  | cons {j k : Invocation} {v : Occurrence} {vs ys : List Occurrence} {children sub : List Tree} {c : Call} :
      c.site.pc = (place j v).pc →
      CodeC10Chain.Destination j.image c k.image k.root →
      k.calls = some ys → Bound k (dispatches ys) sub →
      Bound j vs children → Bound j (v::vs) (.node k sub::children)

theorem Weave.bound (audit : CodeC10ByteAudit.Checked files bundle table)
    (ok : Weave files bundle table j vs children ps)
    (origin : Origin files bundle j) (ran : ∀ v ∈ vs, Active (place j v)) :
    Bound j (dispatches vs) children := by
  induction ok with
  | nil => exact .nil
  | write op h _ ih =>
    simpa [dispatches,h,distinct op] using ih origin (fun _ m => ran _ (List.mem_cons_of_mem _ m))
  | @call j v vs children ps k sub ys ts id edge child done _ _ left right =>
    obtain ⟨s,hit,atPc,_,_⟩ := ran v List.mem_cons_self
    change At j.image j.root s v.id at hit
    rw [id] at hit
    obtain ⟨cs,c,row,listed,pc,name⟩ := edge
    have visit := CodeC10ByteAssets.visit origin.location (CodeC10GuestAssets.site hit)
    have checked := audit.coverage.delivery.chain
    have choice := CodeC10Dispatch.resolve checked.dispatch origin.member visit row listed
      (by rw [pc,Site.pc,atPc]; rfl)
    have dest := CodeC10Chain.linked checked choice name child.location
    rw [show dispatches (v::vs) = v::dispatches vs by simp [dispatches,id]]
    exact .cons pc dest done (left child (fun _ m => active done m))
      (right origin (fun _ m => ran _ (List.mem_cons_of_mem _ m)))

theorem childrenBound (audit : CodeC10ByteAudit.Checked files bundle table)
    (ok : Closed files bundle table j children ps) :
    ∃ vs, j.calls = some vs ∧ Bound j (dispatches vs) children := by
  obtain ⟨origin,vs,done,proof⟩ := ok
  exact ⟨vs,done,proof.bound audit origin (fun _ m => active done m)⟩

end SoraSwap.CodeC10GuestTree
