/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildRequest
import SoraSwap.AssetPathAudit

/-! The initial argument and result registers of the next VM come from
this site's tape. The registry maps a live address to a loaded owner.
The budget is the child limit after the parent-side dispatch charges. -/
namespace SoraSwap.CodeC10ChildLaunch
open CodeC10GuestCalls (Invocation Origin place)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestTree (Edge)
open CodeC10ChildSchema (Spec plan Matches)
open CodeC10ChildCapture (Tape Typed Captured)
open CodeC10ChildInstall (install Placed placed restored)
open CodeC10ChildRequest (request Live)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentStart (input bank memory)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table rows)
open CodeC10TargetRows (Call)
open CodeC10Chain (Location Destination)
open CodeC10Directory (lookup)
open CodeC10Guest (setup execute current)
open AssetAccess (Entry)

deriving instance DecidableEq for CodeImage.File
deriving instance DecidableEq for CodeImage.Root
deriving instance DecidableEq for Loaded

abbrev Registry := String → Option String

def admits (files : List Loaded) (bundle : List Entry) (j : Invocation) :=
  decide (j.source ∈ bundle ∧ j.image ∈ files ∧ j.root ∈ j.image.directory ∧
    j.source.name = CodeC10Chain.qualified (j.image,j.root))

def site (files : List Loaded) (table : Table) (j : Invocation) (v : Occurrence) := do
  let pair ← ((rows files).zip table).find? (fun (p : (CodeImage.File × List CodeImage.Root) × List Call) =>
    p.1 == (j.image.file,j.image.directory))
  pair.2.find? (fun (c : Call) => c.site.pc == (place j v).pc)

def charge (t : Tape) (count : Nat) :=
  32 + 32*(t.rows.length + (CodeC10ChildCapture.suffix t.flag).length) +
    8*(t.rows.length + (CodeC10ChildCapture.suffix t.flag).length + count) +
    (t.rows.map List.length).sum

def enter (e : Seed) (count : Nat) (t : Tape) : Option Invocation := do
  guard (charge t count ≤ e.ctx.gas)
  let o ← install e.cursor e.mem t count
  let k := input o count e.regs e.source e.ctx e.root e.steps
  let _ ← setup k.ctx k.root k.regs
  return k

def launch (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (v : Occurrence) (address : String) (e : Seed) := do
  guard (v.id = 0xa9 ∧ resolve address = some e.ctx.image.file.owner)
  let c ← site files table j v
  guard (e.source.name = c.site.name)
  let s ← plan c.site.name
  let d ← lookup e.ctx.image.file (e.root.address/4)
  let t ← request j v c address s d.results
  let k ← enter e d.results t
  guard (admits files bundle k)
  return k

variable {files : List Loaded} {bundle : List Entry} {table : Table} {j k : Invocation}
  {resolve : Registry} {v : Occurrence} {c : Call} {s : Spec} {count : Nat}
  {t : Tape} {e : Seed} {address : String}

theorem admitted : admits files bundle j ↔ Origin files bundle j := by
  simp only [admits,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
    fun h => ⟨h.member,h.location.loaded,h.location.root,h.location.name⟩⟩

theorem listed (ok : site files table j v = some c) :
    ∃ cs, ((j.image.file,j.image.directory),cs) ∈ (rows files).zip table ∧
      c ∈ cs ∧ c.site.pc = (place j v).pc := by
  obtain ⟨⟨pair,cs⟩,found,located⟩ := Option.bind_eq_some_iff.mp ok
  have eq : pair = (j.image.file,j.image.directory) := by
    simpa using List.find?_some found
  subst pair
  exact ⟨cs,List.mem_of_find?_eq_some found,List.mem_of_find?_eq_some located,
    by simpa using List.find?_some located⟩

theorem chosen (chain : CodeC10Chain.Verified files bundle table)
    (ok : site files table j v = some c) (origin : Origin files bundle k)
    (name : k.source.name = c.site.name) : Destination j.image c k.image k.root := by
  obtain ⟨cs,pair,listed,_⟩ := listed ok
  obtain ⟨f,mem,_,bound,_⟩ := (CodeC10Dispatch.lookup chain.dispatch.targets pair).exact c listed
  obtain ⟨z,here,rfl⟩ := List.mem_map.mp mem
  obtain ⟨r,target⟩ := CodeC10Chain.destination (x := j.image) (y := z) bound
  have other : Location files k.source z r :=
    ⟨here,List.mem_of_getElem? target.ordinal,name.trans target.name⟩
  obtain ⟨rfl,rfl⟩ := CodeC10Chain.identify chain origin.location other
  exact target

theorem bounded (typed : Typed s t) (short : s.width ≤ 4) (limit : count ≤ 8192) :
    charge t count ≤ 66320 := by
  have bound : ∀ xs : List NumericScalar.Scalar, (∀ x ∈ xs, NumericScalar.Valid x) →
      ((xs.map NumericFrame.envelope).map List.length).sum ≤ 148*xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x tail ih =>
      intro valid
      have next := ih (fun y h => valid _ (List.mem_cons_of_mem _ h))
      have size := (NumericFrame.bounds (valid x List.mem_cons_self)).2.2.1
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  have lengths : (t.rows.map List.length).sum ≤ 148*t.rows.length := by
    simpa only [Tape.rows,List.length_map] using bound t.numbers typed.valid
  have eq := typed.width
  unfold charge
  omega

structure Started (e : Seed) (count : Nat) (t : Tape) (k : Invocation) : Prop where
  funded : charge t count ≤ e.ctx.gas
  frame : ∃ o f, install e.cursor e.mem t count = some o ∧
    k = input o count e.regs e.source e.ctx e.root e.steps ∧
    setup k.ctx k.root k.regs = some f

theorem started (go : enter e count t = some k) : Started e count t k := by
  simp only [enter,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨_,budget,o,ok,f,init,rfl⟩ := go
  simp [guard] at budget
  exact ⟨budget,o,f,ok,rfl,init⟩

theorem fresh {f c}
    (matched : Matches f c e.ctx.image e.root s) (typed : Typed s t)
    (initial : e.cursor = CodeC10ArgumentHeap.fresh)
    (funded : ∀ d, lookup e.ctx.image.file (e.root.address/4) = some d →
      charge t d.results ≤ e.ctx.gas) :
    ∃ d k, lookup e.ctx.image.file (e.root.address/4) = some d ∧
      enter e d.results t = some k := by
  obtain ⟨d,found,len,lo,hi,sz,align,_⟩ := matched.descriptor
  obtain ⟨o,ok⟩ := CodeC10ChildInstall.fresh typed ⟨lo,hi⟩ matched.short e.mem
  rw [← initial] at ok
  have stored := placed ok
  have ready := CodeC10ArgumentAdmission.readyWith found stored.valid stored.fits
    (len.trans (stored.length.trans typed.width).symm) sz align
  refine ⟨d,input o d.results e.regs e.source e.ctx e.root e.steps,found,?_⟩
  simp [enter,guard,funded d found,ok,input,ready]

def Received (k : Invocation) (s : Spec) (count : Nat) (t : Tape) :=
  ∃ st, execute k.ctx k.root k.regs k.mem 0 = some st ∧
    ((current st) 11).toNat = s.width ∧ ((current st) 13).toNat = count ∧
    (∀ (i : Nat) x, t.numbers[i]? = some x →
      restored (current st) st.space.mem i = some x) ∧
    ∀ w ∈ CodeC10ChildCapture.suffix t.flag,
      CodeC10WordMemory.load st.space.mem (((current st) 10).toNat+8*t.numbers.length) = w

theorem received (beginning : Started e count t k) (typed : Typed s t) : Received k s count t := by
  obtain ⟨o,f,ok,rfl,init⟩ := beginning.frame
  have p := placed ok
  obtain ⟨_,width,_,out⟩ := CodeC10ArgumentStart.registers p.fits p.valid e.regs
  refine ⟨CodeC10Guest.initial e.ctx e.root (bank o count e.regs) (memory o) f,?_,
    width.trans (p.length.trans typed.width),out,?_,?_⟩
  · rw [execute,init]; rfl
  · intro i x hit
    exact p.restored (typed.valid _ (List.mem_of_getElem? hit)) hit e.regs
  · intro w hit
    exact CodeC10ArgumentWords.readAt (p.words e.regs) (p.inline _ hit)

structure Forwarded (files : List Loaded) (bundle : List Entry) (table : Table)
    (resolve : Registry) (j : Invocation) (v : Occurrence) (address : String)
    (e : Seed) (k : Invocation) : Prop where
  edge : Edge files table j v k
  origin : Origin files bundle k
  addressBound : resolve address = some k.image.file.owner
  handoff : ∃ c s d t st, site files table j v = some c ∧
    Destination j.image c k.image k.root ∧ plan c.site.name = some s ∧
    Matches j.image.file c k.image k.root s ∧
    lookup k.image.file (k.root.address/4) = some d ∧
    Live j v c address s d.results t st ∧
    Started e d.results t k ∧ charge t d.results ≤ 66320 ∧ Received k s d.results t

theorem forwarded {vs : List Occurrence}
    (verified : CodeC10ChildSchema.Verified files table)
    (chain : CodeC10Chain.Verified files bundle table)
    (ran : j.calls = some vs) (hit : v ∈ vs)
    (go : launch files bundle table resolve j v address e = some k) :
    Forwarded files bundle table resolve j v address e k := by
  simp only [launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨_,g,c,pos,_,name,s,h,d,lookupD,t,get,child,enterChild,_,auth,rfl⟩ := go
  simp [guard] at g name auth
  have origin := admitted.mp auth
  have init := started enterChild
  obtain ⟨o,_,_,eq,_⟩ := init.frame
  obtain ⟨cs,pair,mem,pc⟩ := listed pos
  have childName : child.source.name = c.site.name := by rw [eq]; exact name
  obtain ⟨s',matched,_,schema⟩ :=
    CodeC10ChildSchema.target verified chain pair mem origin.location childName
  cases Option.some.inj (matched.symm.trans h)
  obtain ⟨st,active⟩ := CodeC10ChildRequest.live ran hit g.1 get
  have typed := active.arguments.toTyped
  refine ⟨⟨cs,c,pair,mem,pc,childName⟩,origin,by rw [eq]; exact g.2,
    c,s,d,t,st,pos,chosen chain pos origin childName,h,schema,by rw [eq]; exact lookupD,active,
    init,bounded typed schema.short ?_,received init typed⟩
  exact active.result.2.2.1

end SoraSwap.CodeC10ChildLaunch
