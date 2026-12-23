/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeExecution

/-!
Count physical sites separately from paths. The balanced traversal
covers every instruction, including words without a public predecessor.
-/
namespace SoraSwap.CodePhysical
open CodePolicy (Loaded)
open CodeImage (text subjects)
open CodeFlow (Text instruction)
open CodeTargets (Directory Hash Linked)
open AssetAccess (Entry)

abbrev Site := Nat × Nat
abbrev Index := List (String × List Site)

def collect (t : Text) : Nat → Nat → List Site
  | 0, pc =>
    if pc < t.size then
      match instruction t pc with
      | .host id => if subjects.contains id then [(pc,id)] else []
      | _ => []
    else []
  | d+1, pc => collect t d pc ++ collect t d (pc + (1 <<< d))

def check (x : Loaded) (depth : Nat) (row : String × List Site) :=
  let t := text x.file
  t.size ≤ (1 <<< depth) && x.file.owner == row.1 && collect t depth 0 == row.2 &&
    (!(row.2.any fun p => p.2 == 0xa9) ||
      x.directory.any fun r => CodeFlow.within (CodeFlow.need 0xa9) r.mask)

inductive Rows : List Loaded → Index → Prop
  | nil : Rows [] []
  | cons {x xs row rs} (d : Nat) : check x d row = true → Rows xs rs → Rows (x :: xs) (row :: rs)

def sites (rs : Index) := rs.flatMap fun row =>
  row.2.map fun p => (row.1,p.1,p.2)

def totals (rs : Index) := subjects.map fun id =>
  ((sites rs).filter fun s => s.2.2 == id).length

def Has (x : Loaded) (pc id : Nat) :=
  pc < (text x.file).size ∧ instruction (text x.file) pc = .host id ∧ id ∈ subjects

variable {t : Text} {d pc start id : Nat} {files : List Loaded} {x : Loaded}
  {row : String × List Site} {rs : Index} {owner : String}

theorem collected : (pc,id) ∈ collect t d start ↔ start ≤ pc ∧ pc < start + (1 <<< d) ∧
    pc < t.size ∧ instruction t pc = .host id ∧ id ∈ subjects := by
  induction d generalizing start with
  | zero =>
    by_cases h : pc = start
    · subst pc
      cases eq : instruction t start <;> simp [collect,eq] <;> grind
    · have no : ¬ (start ≤ pc ∧ pc < start + (1 <<< 0)) := by simp; omega
      cases eq : instruction t start <;> simp [collect,eq,h] <;> grind
  | succ d ih =>
    rw [collect,List.mem_append,ih,ih,Nat.shiftLeft_eq 1 (d+1),Nat.pow_succ]
    simp only [Nat.shiftLeft_eq]
    grind

theorem row_iff (h : check x d row = true) : (pc,id) ∈ row.2 ↔ Has x pc id := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rw [← h.1.2,collected]
  exact ⟨fun a => a.2.2,fun a => ⟨Nat.zero_le _,by simpa using Nat.lt_of_lt_of_le a.1 h.1.1.1,a⟩⟩

theorem physical (ok : Rows files rs) :
    (owner,pc,id) ∈ sites rs ↔ ∃ y ∈ files, y.file.owner = owner ∧ Has y pc id := by
  induction ok with
  | nil => simp [sites]
  | @cons y ys r rest n h _ ih =>
    have eq : y.file.owner = r.1 := by
      simp only [check,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1.2
    rw [show sites (r :: rest) = r.2.map (fun p => (r.1,p.1,p.2)) ++ sites rest by
      simp [sites],List.mem_append,ih]
    simp only [List.mem_map,Prod.mk.injEq,List.mem_cons]
    constructor
    · rintro (⟨⟨_,_⟩,mem,rfl,rfl,rfl⟩ | ⟨w,mem,same,hit⟩)
      · exact ⟨y,.inl rfl,eq,(row_iff h).mp mem⟩
      · exact ⟨w,.inr mem,same,hit⟩
    · rintro ⟨w,rfl | mem,same,hit⟩
      · exact .inl ⟨(pc,id),(row_iff h).mpr hit,eq.symm.trans same,rfl,rfl⟩
      · exact .inr ⟨w,mem,same,hit⟩

theorem root (ok : Rows files rs) (mem : x ∈ files) (hit : Has x pc 0xa9) :
    ∃ r ∈ x.directory, CodeFlow.within (CodeFlow.need 0xa9) r.mask = true := by
  induction ok with
  | nil => contradiction
  | cons d h _ ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · have present := (row_iff h).mpr hit
      simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',List.any_eq_true] at h
      apply h.2.resolve_left
      rw [List.any_eq_false]
      intro a
      simpa using a _ present
    · exact ih later

variable {bundle : List Entry} {hash : Hash} {dir : Directory}

theorem bound (ok : Rows files rs) (all : CodeTargets.All files bundle hash dir files)
    (mem : x ∈ files) (hit : Has x pc 0xa9) :
    ∃ y c, Linked files bundle hash dir x y ∧ c ∈ y.group.calls ∧ c.site.pc = pc ∧
      CodeLink.Bound x.file y.child.file bundle (hash y.child.file) y.group c := by
  cases CodeTargets.review all mem with
  | leaf absent =>
    obtain ⟨r,inside,yes⟩ := root ok mem hit
    simpa [yes] using List.all_eq_true.mp absent r inside
  | @parent y link =>
    have yes := link.control pc hit.1
    simp only [CodePassage.checkAt,hit.2.1,Bool.and_eq_true,List.any_eq_true,beq_iff_eq] at yes
    obtain ⟨s,atSite,eq,_⟩ := yes.1
    obtain ⟨c,found,rfl⟩ := List.mem_map.mp atSite
    exact ⟨y,c,link,found,eq,link.calls c found⟩

structure Result (files : List Loaded) (bundle : List Entry) (hash : Hash)
    (dir : Directory) (rs : Index) (counts : List Nat) : Prop where
  execution : CodeExecution.Result files bundle hash dir
  unique : ((sites rs).map (fun s => (s.1,s.2.1))).Nodup
  counted : totals rs = counts
  exact : ∀ name pc id, (name,pc,id) ∈ sites rs ↔
    ∃ y ∈ files, y.file.owner = name ∧ Has y pc id
  calls : ∀ x ∈ files, ∀ pc, Has x pc 0xa9 →
    ∃ y c, Linked files bundle hash dir x y ∧ c ∈ y.group.calls ∧ c.site.pc = pc ∧
      CodeLink.Bound x.file y.child.file bundle (hash y.child.file) y.group c

theorem verified {counts : List Nat} (run : CodeExecution.Result files bundle hash dir)
    (ok : Rows files rs) (nd : ((sites rs).map (fun s => (s.1,s.2.1))).Nodup)
    (sizes : totals rs = counts) : Result files bundle hash dir rs counts :=
  ⟨run,nd,sizes,fun _ _ _ => physical ok,fun _ mem _ hit => bound ok run.covered mem hit⟩

end SoraSwap.CodePhysical
