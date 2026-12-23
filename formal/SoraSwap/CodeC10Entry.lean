/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeLocal
import SoraSwap.CodeC10Steps
import SoraSwap.CodeC10Policy
import SoraSwap.CodeC10WriteFlow
import SoraSwap.CodeC10Catalog
import SoraSwap.CodeC10Origin

/-!
Label one bit per distinct direct writer function in an image. Check a
path to *each* of its sites from every public caller and require the
backward closure to be contained in the source call graph. This checks
both directions even when several writes have the same host ID.
-/
namespace SoraSwap.CodeC10Entry
open CodeCatalog (Card)
open CodeC10Catalog (book)
open CodePolicy (number)
open CodeC10Policy (Loaded)
open CodeImage (Root text)
open CodeC10WriteFlow (Marks distance bits)
open CodeFlow (within)
open CodeC10TargetFlow (Reach History Sequential)
open CodeLocal (Calls collect)
open CodeC10Origin (Selected)

abbrev Paths := List (Nat × List Nat)

def cards (x : Loaded) := book.filter fun c => c.owner == x.file.owner

def flag (c : Card) :=
  let fs := ((book.filter fun d => d.owner == c.owner).map Card.name).eraseDups
  1 <<< fs.idxOf c.name

def title (x : Loaded) (r : Root) := x.file.owner ++ "." ++ r.method

def span (c : Card) := c.count + CodeC10Publish.width (number c.op)
def sites (x : Loaded) := (cards x).map fun c => (c.pc,number c.op)

def checkCard (x : Loaded) (m : Marks) (c : Card) :=
  CodeC10Origin.verify x.file c && CodeC10Publish.check x.file c.pc (number c.op) &&
    distance m c.pc == span c && within (flag c) (bits m c.pc)

def path (x : Loaded) (r : Root) (ps : Paths) (c : Card) :=
  ps.any fun p => p.1 == c.pc && CodeC10Steps.walk (text x.file) c.pc (r.address / 4) [] p.2

def agree (x : Loaded) (m : Marks) (r : Root) (ps : Paths) (names : List String) :=
  (cards x).all fun c =>
    if names.contains c.name then path x r ps c
    else !within (flag c) (bits m (r.address / 4))

def rows (x : Loaded) (m : Marks) : List Root → List Paths → Bool
  | [], [] => true
  | r :: rs, p :: ps =>
    distance m (r.address / 4) == 0 &&
      (collect x.file.owner 6 (title x r)).any (agree x m r p) && rows x m rs ps
  | _, _ => false

structure Checked (x : Loaded) (m : Marks) : Prop where
  index : m.sites = sites x
  control : CodeC10WriteFlow.Checked (text x.file) m
  operands : ∀ c ∈ cards x, Selected x.file c ∧ CodeC10Publish.Verified x.file c.pc (number c.op) ∧
    distance m c.pc = span c ∧ within (flag c) (bits m c.pc) = true
  roots : ∀ r ∈ x.directory, distance m (r.address / 4) = 0 ∧
    ∀ c ∈ cards x,
      (Reach (text x.file) (r.address / 4) c.pc ↔ Calls x.file.owner (title x r) c.name) ∧
      (CodeC10Steps.Visit (text x.file) (r.address / 4) c.pc ↔ Calls x.file.owner (title x r) c.name)

variable {x : Loaded} {r : Root} {m : Marks} {c : Card}
  {rs : List Root} {ps : List Paths} {files : List Loaded}

theorem member : c ∈ cards x ↔ c ∈ book ∧ c.owner = x.file.owner := by
  simp [cards]

theorem row (ok : rows x m rs ps = true) (mem : r ∈ rs) :
    distance m (r.address / 4) = 0 ∧ ∃ paths names,
      collect x.file.owner 6 (title x r) = some names ∧ agree x m r paths names = true := by
  induction rs generalizing ps with
  | nil => contradiction
  | cons root tail ih =>
    cases ps with
    | nil => contradiction
    | cons p rest =>
      simp only [rows,Bool.and_eq_true,beq_iff_eq] at ok
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨ok.1.1,p,?_⟩
        cases h : collect x.file.owner 6 (title x r) with
        | none => simp [h] at ok
        | some names => exact ⟨names,rfl,by simpa [h] using ok.1.2⟩
      · exact ih ok.2 later

theorem checked (depth : Nat) (ps : List Paths)
    (index : m.sites = sites x)
    (control : CodeC10WriteFlow.check (text x.file) m depth = true)
    (tests : (cards x).all (checkCard x m) = true)
    (paths : rows x m x.directory ps = true) : Checked x m := by
  have proof := CodeC10WriteFlow.checked control
  simp only [checkCard,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at tests
  refine ⟨index,proof,?_,?_⟩
  · intro card mem
    obtain ⟨⟨⟨valid,bounds⟩,len⟩,cap⟩ := tests card mem
    exact ⟨CodeC10Origin.selected valid,CodeC10Publish.verified bounds,len,cap⟩
  intro root entry
  obtain ⟨zero,witnesses,names,found,valid⟩ := row paths entry
  refine ⟨zero,?_⟩
  intro card mem
  have h := List.all_eq_true.mp valid card mem
  rw [← CodeLocal.collected found]
  by_cases used : card.name ∈ names
  · simp only [List.contains_iff_mem,used,ite_true,path,List.any_eq_true,
      Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨_,_,_,walk⟩ := h
    have visit := CodeC10Steps.visited walk (start := root.address / 4) .initial
    exact ⟨⟨fun _ => used,fun _ => CodeC10Steps.reached visit⟩,⟨fun _ => used,fun _ => visit⟩⟩
  · simp only [List.contains_iff_mem,used,ite_false,Bool.not_eq_true'] at h
    have safe := CodeC10WriteFlow.bounded proof (x.proof.all root entry).live
    have absent : ¬ Reach (text x.file) (root.address / 4) card.pc := by
      intro reach
      have cap := CodeFlow.trans (tests card mem).2 (CodeC10WriteFlow.flags proof safe reach)
      exact Bool.false_ne_true (h.symm.trans cap)
    exact ⟨iff_of_false absent used,iff_of_false (fun path => absent (CodeC10Steps.reached path)) used⟩

theorem physical {pc id : Nat} (ok : Checked x m) (direct : CodePublish.Direct id) :
    (pc < (text x.file).size ∧ CodeC10Control.instruction (text x.file) pc = .host id) ↔
    ∃ c ∈ book, c.owner = x.file.owner ∧ c.pc = pc ∧ number c.op = id := by
  constructor
  · rintro ⟨live,seen⟩
    have hit := CodeC10WriteFlow.listed ok.control live direct seen
    rw [ok.index,sites,List.mem_map] at hit
    obtain ⟨c,mem,eq⟩ := hit
    exact ⟨c,(member.mp mem).1,(member.mp mem).2,Prod.mk.inj eq⟩
  · rintro ⟨c,mem,name,rfl,rfl⟩
    have result := (ok.operands c (member.mpr ⟨mem,name⟩)).2.1
    exact ⟨result.bounds.2,result.host⟩

theorem through (ok : Checked x m) (root : r ∈ x.directory)
    {s : CodeFlow.State} {prior : List Nat}
    (ran : History (text x.file) (r.address / 4) s prior) (mem : c ∈ cards x)
    (seen : s.pc = c.pc) :
    Sequential (text x.file) (r.address / 4) c.pc (span c) prior ∧
    Calls x.file.owner (title x r) c.name := by
  obtain ⟨began,allowed⟩ := ok.roots r root
  have record := CodeC10WriteFlow.straight ok.control
    (CodeC10WriteFlow.bounded ok.control (x.proof.all _ root).live) began ran
  have reach := (CodeC10TargetFlow.stack (CodeC10TargetFlow.run ran)).1
  rw [seen] at reach record
  rw [(ok.operands c mem).2.2.1] at record
  exact ⟨record.1,(allowed c mem).1.mp reach⟩

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs m} : Checked x m → All xs → All (x :: xs)

theorem find (ok : All files) (mem : x ∈ files) : ∃ g, Checked x g := by
  induction ok with
  | nil => contradiction
  | cons first _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨_,first⟩
    · exact ih later

structure Verified (files : List Loaded) : Prop where
  checked : All files
  total : ∀ c ∈ book, ∃ x ∈ files, c.owner = x.file.owner

def complete (files : List Loaded) :=
  book.all fun c => files.any fun x => c.owner == x.file.owner

theorem verified (proof : All files) (cover : complete files = true) : Verified files := by
  simp only [complete,List.all_eq_true,List.any_eq_true,beq_iff_eq] at cover
  exact ⟨proof,cover⟩

theorem write (ok : Verified files) {name : String} {i : Nat} {w : AssetBinding.Write}
    (listed : ∃ f ∈ AssetBindings.all, f.name = name ∧ f.writes[i]? = some w) :
    ∃ c ∈ book, c.name = name ∧ c.ordinal = i ∧ c.write = w ∧
      ∃ x ∈ files, Selected x.file c ∧ CodeC10Publish.Verified x.file c.pc (number c.op) ∧
        ∀ r ∈ x.directory, CodeC10Steps.Visit (text x.file) (r.address / 4) c.pc ↔
          Calls x.file.owner (title x r) c.name := by
  obtain ⟨c,mem,n,o,s⟩ := CodeC10Catalog.covers.mp listed
  obtain ⟨x,hit,owner⟩ := ok.total c mem
  obtain ⟨m,h⟩ := find ok.checked hit
  have here := member.mpr ⟨mem,owner⟩
  have packet := h.operands c here
  exact ⟨c,mem,n,o,s,x,hit,packet.1,packet.2.1,fun r root => ((h.roots r root).2 c here).2⟩

theorem reached (ok : Verified files) (mem : x ∈ files) (entry : r ∈ x.directory)
    {s : CodeFlow.State} {prior : List Nat} {id : Nat}
    (ran : History (text x.file) (r.address / 4) s prior)
    (direct : CodePublish.Direct id)
    (seen : CodeC10Control.instruction (text x.file) s.pc = .host id) :
    ∃ c ∈ book, c.owner = x.file.owner ∧ c.pc = s.pc ∧ number c.op = id ∧
      (∃ f ∈ AssetBindings.all, f.name = c.name ∧ f.writes[c.ordinal]? = some c.write) ∧
      Calls x.file.owner (title x r) c.name ∧
      Sequential (text x.file) (r.address / 4) c.pc (span c) prior ∧
      Selected x.file c ∧ CodeC10Publish.Verified x.file c.pc id ∧
      ∀ d ∈ book, d.owner = x.file.owner → d.pc = s.pc → d = c := by
  obtain ⟨m,h⟩ := find ok.checked mem
  have live := ((x.proof.all r entry).execution s (CodeC10TargetFlow.run ran)).1
  obtain ⟨c,listed,owner,pc,op⟩ := (physical h direct).mp ⟨live,seen⟩
  have card := member.mpr ⟨listed,owner⟩
  obtain ⟨history,call⟩ := through h entry ran card pc.symm
  obtain ⟨selected,publication,_⟩ := h.operands c card
  refine ⟨c,listed,owner,pc,op,CodeC10Catalog.source listed,call,history,
    selected,op ▸ publication,?_⟩
  intro d present name place
  apply CodeC10Catalog.address present listed
  simp [Card.address,name,owner,place,pc]

end SoraSwap.CodeC10Entry
