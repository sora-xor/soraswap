/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeLink

/-!
For every embedded entrypoint, check both directions of the correspondence
between per-site reachability and direct imports, before expanding any
callee. Each positive label needs a path to the very same call PC.
-/
namespace SoraSwap.CodeRows
open CodeFlow (Text Reach instruction edges within)
open CodeImage (File Root text)
open CodeLink (Group Call)
open CodePassage (distance bits)
open AssetAccess (Entry)

def walk (t : Text) (goal pc : Nat) : List Nat → Bool
  | [] => pc == goal
  | q :: qs => (edges pc (instruction t pc)).contains q && walk t goal q qs

structure Row where
  index : Nat
  paths : List (Nat × List Nat)

def marked (g : Group) (r : Root) (c : Call) :=
  within c.site.flag (bits g.marks (r.address / 4))

def names (e : Entry) := (CodeDispatch.children e.plan).map Prod.fst

def valid (f : File) (g : Group) (r : Root) (row : Row) (e : Entry) :=
  e.name == f.owner ++ "." ++ r.method &&
  distance g.marks (r.address / 4) == 0 &&
  (g.calls.all fun c => !marked g r c ||
    ((names e).contains c.site.name && row.paths.any fun p =>
      p.1 == c.site.pc && walk (text f) c.site.pc (r.address / 4) p.2)) &&
  (names e).all fun name => g.calls.any fun c => marked g r c && c.site.name == name

def check (f : File) (g : Group) (bundle : List Entry) : List Root → List Row → Bool
  | [], [] => true
  | r :: rs, row :: rows =>
      bundle[row.index]?.any (valid f g r row) && check f g bundle rs rows
  | _, _ => false

structure Compared (f : File) (g : Group) (r : Root) (e : Entry) : Prop where
  named : e.name = f.owner ++ "." ++ r.method
  start : distance g.marks (r.address / 4) = 0
  agrees : ∀ c ∈ g.calls, marked g r c = true →
    c.site.name ∈ names e ∧ Reach (text f) (r.address / 4) c.site.pc
  total : ∀ name ∈ names e, ∃ c ∈ g.calls, marked g r c = true ∧ c.site.name = name

variable {t : Text} {pc goal start : Nat} {path : List Nat} {f : File} {g : Group}
  {r : Root} {row : Row} {e : Entry} {bundle : List Entry} {rs : List Root} {rows : List Row}

theorem reached (h : walk t goal pc path = true) (prior : Reach t start pc) :
    Reach t start goal := by
  induction path generalizing pc with
  | nil =>
    rw [walk,beq_iff_eq] at h
    exact h ▸ prior
  | cons q qs ih =>
    rw [walk,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.2 (.more prior h.1)

theorem compared (ok : valid f g r row e = true) : Compared f g r e := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true] at ok
  refine ⟨ok.1.1.1,ok.1.1.2,?_,ok.2⟩
  intro c mem yes
  have h := ok.1.2 c mem
  simp only [yes,Bool.not_true,Bool.false_or,Bool.and_eq_true,List.contains_iff_mem,
    List.any_eq_true] at h
  obtain ⟨name,_,_,_,path⟩ := h
  exact ⟨name,reached path .here⟩

theorem checked (ok : check f g bundle rs rows = true) (mem : r ∈ rs) :
    ∃ b ∈ bundle, Compared f g r b := by
  induction rs generalizing rows with
  | nil => contradiction
  | cons a rest ih =>
    cases rows with
    | nil => contradiction
    | cons b bs =>
      rw [check,Bool.and_eq_true] at ok
      rcases List.mem_cons.mp mem with rfl | later
      · cases hit : bundle[b.index]? with
        | none => simp [hit] at ok
        | some x => exact ⟨x,List.mem_of_getElem? hit,compared (row := b) (by simpa [hit] using ok.1)⟩
      · exact ih ok.2 later

end SoraSwap.CodeRows
