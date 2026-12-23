/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeLocal
import SoraSwap.CodeSteps

/-!
Label one bit per distinct direct writer function in an image. Check a
path to *each* of its sites from every public caller and require the
backward closure to be contained in the source call graph. This checks
both directions even when several writes have the same host ID.
-/
namespace SoraSwap.CodeEntry
open CodeCatalog (Card book)
open CodePolicy (Loaded number)
open CodeImage (Root text)
open CodePassage (Marks distance bits)
open CodeFlow (Reach within)
open CodeLocal (Calls collect)
open CodeOrigin (start stop Selected)

abbrev Paths := List (Nat × List Nat)

def cards (x : Loaded) := book.filter fun c => c.owner == x.file.owner

def flag (c : Card) :=
  let fs := ((book.filter fun d => d.owner == c.owner).map Card.name).eraseDups
  1 <<< fs.idxOf c.name

def title (x : Loaded) (r : Root) := x.file.owner ++ "." ++ r.method

def checkCard (x : Loaded) (m : Marks) (c : Card) :=
  CodeOrigin.verify x.file c && c.pc < (text x.file).size &&
    distance m (stop c) == c.count && within (flag c) (bits m c.pc)

def path (x : Loaded) (r : Root) (ps : Paths) (c : Card) :=
  ps.any fun p => p.1 == c.pc && CodeSteps.walk (text x.file) c.pc (r.address / 4) [] p.2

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
  control : CodePassage.Checked (text x.file) m
  operands : ∀ c ∈ cards x, Selected x.file c ∧ c.pc < (text x.file).size ∧
    distance m (stop c) = c.count ∧ within (flag c) (bits m c.pc) = true
  roots : ∀ r ∈ x.directory, distance m (r.address / 4) = 0 ∧
    ∀ c ∈ cards x,
      (Reach (text x.file) (r.address / 4) c.pc ↔ Calls x.file.owner (title x r) c.name) ∧
      (CodeSteps.Visit (text x.file) (r.address / 4) c.pc ↔ Calls x.file.owner (title x r) c.name)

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
    (control : CodePassage.check (text x.file) m depth = true)
    (tests : (cards x).all (checkCard x m) = true)
    (paths : rows x m x.directory ps = true) : Checked x m := by
  have proof := CodePassage.checked control
  simp only [checkCard,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at tests
  refine ⟨proof,?_,?_⟩
  · intro card mem
    obtain ⟨⟨⟨valid,bounds⟩,len⟩,cap⟩ := tests card mem
    exact ⟨CodeOrigin.selected valid,bounds,len,cap⟩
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
    have visit := CodeSteps.visited walk (start := root.address / 4) .initial
    exact ⟨⟨fun _ => used,fun _ => CodeSteps.reached visit⟩,⟨fun _ => used,fun _ => visit⟩⟩
  · simp only [List.contains_iff_mem,used,ite_false,Bool.not_eq_true'] at h
    have safe := CodePassage.bounded proof (x.proof.all root entry).2.2.1
    have absent : ¬ Reach (text x.file) (root.address / 4) card.pc := by
      intro reach
      have cap := CodeFlow.trans (tests card mem).2 (CodePassage.flags proof safe reach)
      exact Bool.false_ne_true (h.symm.trans cap)
    exact ⟨iff_of_false absent used,iff_of_false (fun path => absent (CodeSteps.reached path)) used⟩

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

end SoraSwap.CodeEntry
