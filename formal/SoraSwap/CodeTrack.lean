/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRecipes

/-!
Check each mode from the named activation. A mandatory miss closes all
the paths to the affected selections. Otherwise all required words must
appear at the corresponding selection or return. Different activations
of the same code may have different read outcomes.
-/
namespace SoraSwap.CodeTrack
open CodeFacts (Query Word Bank Extends read load bank)
open CodeRecipes (Job Goal goals modes jobs returned missing profile)
open CodeValues (Presence Tree get Run)
open CodeCatalog (Place)
open CodeImage (text File)
open CodeFlow (fetch)
open CodePolicy (Loaded)

def inspect : Place → Query Word
  | .reg i => read (.reg i)
  | .stack n => read (.stack n)
  | .load i n => do let base ← read (.reg i); load base n
  | .dereference k n => do let base ← read (.stack k); load base n
  | _ => CodeFacts.unknown

def allocated (f : File) (j : Job) :=
  let w := fetch (text f) j.root
  if j.bytes ≤ 128 then w == 0x201f1f00 + (256 - j.bytes)
  else w >>> 16 == 0x351a && CodeBinding.scalar f (w % 65536) == some (2^64 - j.bytes) &&
       fetch (text f) (j.root+1) == 0x011f1f1a

def header (x : Loaded) (j : Job) :=
  (j.privateRead || x.directory.any fun r => r.address == j.root*4 && r.method == j.method) &&
    allocated x.file j &&
    (j.required ++ j.optional).all fun i => fetch (text x.file) i == 0x60000050

def claim (tree : Tree) (failed : Bool) (g : Goal) :=
  if failed then (get tree g.start).isNone
  else (get tree g.start).any fun fs =>
    g.terms.all fun a => decide ((inspect a.2.1).run (bank fs) = some a.2.2)

def ending (f : File) (tree : Tree) (j : Job) (m : Presence) :=
  match returned j m with
  | none => true
  | some (pc,v) => fetch (text f) pc == 0x48000100 &&
      (get tree pc).any fun fs => decide (bank fs (.out 0) = some v)

def verify (f : File) (j : Job) (m : Presence) (tree : Tree) :=
  CodeValues.check f m j.entry tree &&
    (goals j m).all (claim tree ((missing j).contains m)) && ending f tree j m

variable {x : Loaded} {f : File} {j : Job} {m : Presence} {tree : Tree} {s : Bank}
  {g : Goal} {i : Nat} {w : Word}

def Holds (g : Goal) (s : Bank) :=
  ∀ a ∈ g.terms, (inspect a.2.1).run s = some a.2.2

structure Checked (f : File) (j : Job) (m : Presence) : Prop where
  words : ∀ g ∈ goals j m, ∀ s, Run f m j.entry g.start s → m ∉ missing j ∧ Holds g s
  result : ∀ i w, returned j m = some (i,w) → fetch (text f) i = 0x48000100 ∧
    ∀ s, Run f m j.entry i s → s (.out 0) = some w

theorem verified (cert : verify f j m tree = true) : Checked f j m := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true] at cert
  obtain ⟨⟨valid,claims⟩,ends⟩ := cert
  constructor
  · intro goal mem state path
    obtain ⟨fs,found,h⟩ := CodeValues.invariant valid path
    have hit := List.all_eq_true.mp claims goal mem
    simp [claim,found] at hit
    refine ⟨hit.1,?_⟩
    intro arg used
    exact (inspect _).stable h _ (hit.2 arg.1 arg.2.1 arg.2.2 used)
  · intro pc v atEnd
    simp only [ending,atEnd,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,decide_eq_true_eq] at ends
    obtain ⟨ret,fs,found,ok⟩ := ends
    refine ⟨ret,fun state path => ?_⟩
    apply CodeValues.value valid path
    rw [found]
    exact ok

def selected (x : Loaded) := jobs.filter fun j => j.owner == x.file.owner

inductive Modes (f : File) (j : Job) : List Presence → Prop
  | nil : Modes f j []
  | cons {m ms} (t : Tree) : verify f j m t = true → Modes f j ms → Modes f j (m::ms)

inductive Images (x : Loaded) : List Job → Prop
  | nil : Images x []
  | cons {j js} : header x j = true → Modes x.file j (modes j) → Images x js → Images x (j::js)

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs} : Images x (selected x) → All xs → All (x::xs)

theorem mode {ms : List Presence} (ok : Modes f j ms) (mem : m ∈ ms) : Checked f j m := by
  induction ok with
  | nil => contradiction
  | cons t test _ ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · exact verified test
    · exact ih more

theorem image {js : List Job} (ok : Images x js) (mem : j ∈ js) :
    header x j = true ∧ Modes x.file j (modes j) := by
  induction ok with
  | nil => contradiction
  | cons head all _ ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · exact ⟨head,all⟩
    · exact ih more

variable {files : List Loaded}

theorem instanceOf (ok : All files) (mem : x ∈ files) (plan : j ∈ jobs)
    (owner : j.owner = x.file.owner) (found : Nat → Bool) :
    header x j = true ∧ Checked x.file j (profile j found) := by
  induction ok with
  | nil => contradiction
  | cons a _ ih =>
    rcases List.mem_cons.mp mem with rfl | more
    · obtain ⟨atPC,ms⟩ := image a (List.mem_filter.mpr ⟨plan,beq_iff_eq.mpr owner⟩)
      exact ⟨atPC,mode ms (CodeRecipes.classified j found)⟩
    · exact ih more

theorem required {found : Nat → Bool} (hit : profile j found ∉ missing j) :
    ∀ pc ∈ j.required, found pc = true := by
  unfold profile at hit
  split at hit
  · rename_i eq
    exact False.elim (hit (List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some eq,rfl⟩))
  · rename_i eq
    simpa using List.find?_eq_none.mp eq

end SoraSwap.CodeTrack
