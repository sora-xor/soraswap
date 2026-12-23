/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Track

/-!
An untrusted path can demonstrate that a successful selection is
reachable in the symbolic model. Each step uses the entire preceding
symbolic state, independently of the proposed inductive facts.
-/
namespace SoraSwap.CodeC10Walk
open CodeValues (Presence)
open CodeC10Values (Run initial step next)
open CodeFacts (Bank)
open CodeC10Image (File)

def walk (f : File) (m : Presence) (goal i : Nat) (s : Bank) : List Nat → Bool
  | [] => i == goal
  | j :: more => (next f i s).contains j && walk f m goal j (step f m i s) more

variable {f : File} {m : Presence} {root goal i : Nat} {s : Bank} {path : List Nat}

theorem visit (h : walk f m goal i s path = true) (before : Run f m root i s) :
    ∃ t, Run f m root goal t := by
  induction path generalizing i s with
  | nil =>
    simp [walk] at h
    exact ⟨s,h ▸ before⟩
  | cons j rest ih =>
    rw [walk,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ih h.2 (.more before h.1 (fun _ _ known => known))

open CodeRecipes (Job scenarios)
open CodeC10Recipes (goals returned entry)
open CodeC10Policy (Loaded)

def stops (j : Job) (marks : Presence) :=
  (goals j marks).map (·.start) ++ (returned j marks).toList.map Prod.fst

abbrev Route := Nat × Presence × Nat × List Nat

def check (x : Loaded) (routes : List Route) :=
  (CodeC10Track.selected x).all fun j => (scenarios j).all fun marks =>
    (stops j marks).all fun pc => routes.any fun a =>
      a.1 == (entry j) && decide (a.2.1 = marks) && a.2.2.1 == pc &&
        walk x.file marks pc (entry j) initial a.2.2.2

def Reachable (x : Loaded) :=
  ∀ j ∈ CodeC10Track.selected x, ∀ marks ∈ scenarios j, ∀ pc ∈ stops j marks,
    ∃ s, Run x.file marks (entry j) pc s

theorem checked {x : Loaded} {routes : List Route} (valid : check x routes = true) :
    Reachable x := by
  intro j listed marks ok pc mem
  simp only [check,List.all_eq_true,List.any_eq_true,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq] at valid
  obtain ⟨_,_,_,path⟩ := valid j listed marks ok pc mem
  exact visit path (.start (fun _ _ known => known))

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs} : Reachable x → All xs → All (x::xs)

theorem atImage {files : List Loaded} {x : Loaded} (ok : All files) (member : x ∈ files) :
    Reachable x := by
  induction ok with
  | nil => contradiction
  | cons current _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact current
    · exact ih later

end SoraSwap.CodeC10Walk
