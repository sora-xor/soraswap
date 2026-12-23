/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeTrack

/-!
Check acyclicity in a single activation, including the frame allocation
and both arms of every branch. A returning private call continues at
the following word. Its child runs in a separate activation.
-/
namespace SoraSwap.CodeRanks
open CodeFlow (Text Inst instruction admitted edges)
open CodeImage (File text)
open CodeFacts (Bank)
open CodeValues (Presence Run)
open CodeRecipes (Job jobs modes returned)
open CodePolicy (Loaded)

def successors (i : Nat) : Inst → List Nat
  | .call _ => [i+1]
  | op => edges i op

structure Plan where
  first : Nat
  depth : Nat
  levels : Nat
  exit : Nat

/-- Sixteen bits per instruction. Zero denotes an untracked instruction. -/
def rank (p : Plan) (i : Nat) :=
  if p.first ≤ i ∧ i < p.first + (1 <<< p.depth) then
    (p.levels >>> (16 * (i - p.first))) % 65536
  else 0

def row (t : Text) (p : Plan) (i : Nat) :=
  let op := instruction t i
  rank p i == 0 ||
    (i < t.size && admitted op && (if op = .ret then i == p.exit else true) &&
      (successors i op).all fun q => 0 < rank p q && rank p q < rank p i)

def scan (t : Text) (p : Plan) : Nat → Nat → Bool
  | 0, lo => row t p lo
  | d+1, lo => scan t p d lo && scan t p d (lo + (1 <<< d))

def check (t : Text) (j : Job) (p : Plan) :=
  0 < rank p j.root && 0 < rank p j.entry &&
  0 < rank p p.exit && decide (instruction t p.exit = .ret) &&
  ((modes j).all fun m => match returned j m with
    | some (i,_) => i == p.exit
    | none => true) &&
  scan t p p.depth p.first

variable {t : Text} {j : Job} {p : Plan} {i q d lo start : Nat}
  {f : File} {m : Presence} {s : Bank} {xs : List Nat}

theorem covered (ok : scan t p d lo = true) (low : lo ≤ i)
    (high : i < lo + (1 <<< d)) : row t p i = true := by
  induction d generalizing lo with
  | zero =>
    have eq : lo = i := by simp only [Nat.shiftLeft_zero] at high; omega
    exact eq ▸ ok
  | succ d ih =>
    rw [scan,Bool.and_eq_true] at ok
    rw [Nat.shiftLeft_eq,Nat.pow_succ] at high
    by_cases half : i < lo + (1 <<< d)
    · exact ih ok.1 low half
    · exact ih ok.2 (by omega) (by simp only [Nat.shiftLeft_eq]; omega)

structure Valid (t : Text) (j : Job) (p : Plan) : Prop where
  root : 0 < rank p j.root
  entry : 0 < rank p j.entry
  exit : 0 < rank p p.exit ∧ instruction t p.exit = .ret
  expected : ∀ m ∈ modes j, ∀ i v, returned j m = some (i,v) → i = p.exit
  live : ∀ i, 0 < rank p i → i < t.size ∧ admitted (instruction t i) = true ∧
    (instruction t i = .ret → i = p.exit)
  falls : ∀ i, 0 < rank p i → ∀ q ∈ successors i (instruction t i),
    0 < rank p q ∧ rank p q < rank p i

theorem verified (cert : check t j p = true) : Valid t j p := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at cert
  obtain ⟨⟨⟨⟨⟨rt,en⟩,positive⟩,ret⟩,ends⟩,checked⟩ := cert
  have atPC (k : Nat) (pos : 0 < rank p k) : row t p k = true := by
    unfold rank at pos
    split at pos
    · rename_i inside
      exact covered checked inside.1 inside.2
    · contradiction
  refine ⟨rt,en,⟨positive,ret⟩,?_,?_,?_⟩
  · intro marks mem pc v hit
    have same := ends marks mem
    simpa [hit] using same
  · intro k pos
    have h := atPC k pos
    simp [row,Nat.ne_of_gt pos] at h
    exact ⟨h.1.1.1,h.1.1.2,fun eq => h.1.2.resolve_left (fun ne => ne eq)⟩
  · intro k pos
    have h := atPC k pos
    simp [row,Nat.ne_of_gt pos] at h
    exact h.2

/-- The current PC is separate from the list of prior visits, newest first. -/
inductive Path (t : Text) (start : Nat) : Nat → List Nat → Prop
  | here : Path t start start []
  | more {i q : Nat} {xs : List Nat} : Path t start i xs → q ∈ successors i (instruction t i) →
      Path t start q (i::xs)

theorem Valid.path (ok : Valid t j p) (first : 0 < rank p start)
    (steps : Path t start i xs) :
    0 < rank p i ∧ xs.length + rank p i ≤ rank p start ∧
    (∀ k ∈ xs, rank p i < rank p k) ∧ (i :: xs).Nodup := by
  induction steps with
  | here => simp [first]
  | @more k q prior _ step ih =>
    have ⟨pos,lt⟩ := ok.falls k ih.1 q step
    have earlier : ∀ a ∈ k::prior, rank p q < rank p a := by
      intro a mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact lt
      · exact Nat.lt_trans lt (ih.2.2.1 a tail)
    refine ⟨pos,?_,earlier,List.nodup_cons.mpr ⟨?_,ih.2.2.2⟩⟩
    · have le := ih.2.1
      simp only [List.length_cons]
      omega
    · exact fun seen => Nat.lt_irrefl _ (earlier _ seen)

theorem edge (step : q ∈ CodeValues.next f i s) :
    q ∈ successors i (instruction (text f) i) := by
  unfold CodeValues.next at step
  cases op : instruction (text f) i <;> rw [op] at step <;> try exact step
  generalize eq : (CodeValues.taken (CodeFlow.fetch (text f) i)).run s = ans at step
  cases ans with
  | none => exact step
  | some b => cases b <;> simp [CodeValues.alternatives] at step <;>
      simp [successors,edges,step]

theorem history (steps : Run f m start i s) : ∃ xs, Path (text f) start i xs := by
  induction steps with
  | start => exact ⟨[],.here⟩
  | more _ step _ ih =>
    obtain ⟨prior,h⟩ := ih
    exact ⟨_,.more h (edge step)⟩

theorem Valid.run (ok : Valid (text f) j p) (steps : Run f m j.entry i s) :
    0 < rank p i ∧ (instruction (text f) i = .ret → i = p.exit) ∧
    ∀ q ∈ CodeValues.next f i s, rank p q < rank p i := by
  obtain ⟨_,trace⟩ := history steps
  have pos := (ok.path ok.entry trace).1
  exact ⟨pos,(ok.live i pos).2.2,fun q h => (ok.falls i pos q (edge h)).2⟩

inductive Images (x : Loaded) : List Job → Prop
  | nil : Images x []
  | cons {j js} (p : Plan) : check (text x.file) j p = true →
      Images x js → Images x (j::js)

inductive All : List Loaded → Prop
  | nil : All []
  | cons {x xs} : Images x (CodeTrack.selected x) → All xs → All (x::xs)

variable {x : Loaded} {files : List Loaded}

theorem image {js : List Job} (ok : Images x js) (mem : j ∈ js) :
    ∃ p, Valid (text x.file) j p := by
  induction ok with
  | nil => contradiction
  | cons p cert _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨p,verified cert⟩
    · exact ih tail

theorem instanceOf (ok : All files) (mem : x ∈ files) (job : j ∈ jobs)
    (owner : j.owner = x.file.owner) : ∃ p, Valid (text x.file) j p := by
  induction ok with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact image head (List.mem_filter.mpr ⟨job,beq_iff_eq.mpr owner⟩)
    · exact ih tail

end SoraSwap.CodeRanks
