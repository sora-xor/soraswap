/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFacts

/-!
Check symbolic facts at instruction boundaries. The untrusted certificate
chooses the facts. The kernel requires initialization at the entry and
preservation along every edge, including both arms of an unknown test.
Private calls are single, returning transitions with explicit ABI effects.
-/
namespace SoraSwap.CodeValues
open CodeFacts
open CodeImage (File text)
open CodeFlow (fetch instruction edges Inst)

abbrev Presence := List (Nat × Bool)

def d (w : Nat) := (w >>> 16) % 256
def x (w : Nat) := (w >>> 8) % 256
def y (w : Nat) := w % 256

def compute (f : File) (w : Nat) : Query Word :=
  let op := w >>> 24
  if op == 0x34 then pure (.lit (w % 65536))
  else if op == 0x35 then
    match CodeBinding.scalar f (w % 65536) with
    | none => unknown
    | some n => pure (.num n)
  else do
    let a ← reg (x w)
    if op == 0x30 then load a (y w)
    else if op == 0x20 && y w < 128 then add a (y w)
    else if op == 0x01 then do
      let .num n ← reg (y w) | unknown
      add a n
    else if op == 0x0f || op == 0x0e then do
      let b ← reg (y w)
      let test ← equal a b
      pure (choose (test == (op == 0x0e)))
    else unknown

def aligned : Loc → Bool
  | .reg _ => false
  | .stack n | .out n | .heap _ n => n % 8 == 0

def store (w : Nat) (k : Loc) : Query Word :=
  match k with
  | .reg _ => read k
  | _ => do
    let base ← reg (d w)
    let dest ← address base (y w)
    if !(aligned dest && aligned k) then unknown
    else if dest = k then reg (x w)
    else read k

def effect (f : File) (marks : Presence) (i : Nat) (k : Loc) : Query Word :=
  let w := fetch (text f) i
  match instruction (text f) i with
  | .call dst => call dst k
  | .host _ => host i w (marks.lookup i) k
  | .next =>
    if w >>> 24 == 0x31 then store w k
    else if k = .reg (d w) then compute f w else read k
  | _ => read k

def step (f : File) (marks : Presence) (i : Nat) (s : Bank) : Bank :=
  fun k => (effect f marks i k).run s

def taken (w : Nat) : Query Bool := do
  let a ← reg (d w)
  let b ← reg (x w)
  let test ← equal a b
  if w >>> 24 == 0x40 then pure test
  else if w >>> 24 == 0x41 then pure (!test)
  else unknown

def alternatives (i dst : Nat) : Option Bool → List Nat
  | some true => [dst]
  | some false => [i+1]
  | none => [dst,i+1]

def next (f : File) (i : Nat) (s : Bank) :=
  match instruction (text f) i with
  | .call _ => [i+1]
  | .branch dst => alternatives i dst ((taken (fetch (text f) i)).run s)
  | op => edges i op

variable {f : File} {marks : Presence} {i j entry : Nat} {s t : Bank}

theorem advance (h : Extends s t) : Extends (step f marks i s) (step f marks i t) :=
  fun k => (effect f marks i k).stable h

theorem narrow (h : Extends s t) (mem : j ∈ next f i t) : j ∈ next f i s := by
  unfold next at *
  cases eq : instruction (text f) i <;> rw [eq] at mem <;> try exact mem
  rename_i dst
  let q := taken (fetch (text f) i)
  change j ∈ alternatives i dst (q.run t) at mem
  change j ∈ alternatives i dst (q.run s)
  cases hx : q.run s with
  | none =>
    generalize e : q.run t = ans at mem
    cases ans with
    | none => exact mem
    | some b => cases b <;> simp [alternatives] at mem ⊢ <;> simp [mem]
  | some b => rwa [q.stable h b hx] at mem

def initial : Bank
  | .reg 10 => some .table
  | .reg 12 => some .output
  | .reg 31 => some (.frame 0)
  | _ => none

/-- Start just after the checked frame allocation. A forgotten result
    may become any symbolic word at the next instruction. -/
inductive Run (f : File) (marks : Presence) (entry : Nat) : Nat → Bank → Prop
  | start {s : Bank} : Extends initial s → Run f marks entry entry s
  | more {i j : Nat} {s t : Bank} : Run f marks entry i s → j ∈ next f i s →
      Extends (step f marks i s) t → Run f marks entry j t

inductive Tree where
  | empty
  | node (i : Nat) (fs : Facts) (left right : Tree)

def get : Tree → Nat → Option Facts
  | .empty, _ => none
  | .node pc facts left right, i =>
    if i = pc then some facts else if i < pc then get left i else get right i

def all (test : Nat → Facts → Bool) : Tree → Bool
  | .empty => true
  | .node i fs a b => test i fs && all test a && all test b

theorem found {test : Nat → Facts → Bool} {tree : Tree} {fs : Facts}
    (checked : all test tree = true) (hit : get tree i = some fs) : test i fs = true := by
  induction tree with
  | empty => contradiction
  | node pc facts left right a b =>
    simp only [all,Bool.and_eq_true] at checked
    rw [get] at hit
    split at hit
    · rename_i eq
      cases hit
      exact eq.symm ▸ checked.1.1
    · split at hit
      · exact a checked.1.2 hit
      · exact b checked.2 hit

def row (f : File) (marks : Presence) (tree : Tree) (i : Nat) (fs : Facts) :=
  i < (text f).size && CodeFlow.admitted (instruction (text f) i) &&
    (next f i (bank fs)).all fun j => (get tree j).any (satisfies (step f marks i (bank fs)))

def check (f : File) (marks : Presence) (entry : Nat) (tree : Tree) :=
  (get tree entry).any (satisfies initial) && all (row f marks tree) tree

variable {tree : Tree}

theorem invariant (ok : check f marks entry tree = true) (path : Run f marks entry i s) :
    ∃ fs, get tree i = some fs ∧ Extends (bank fs) s := by
  simp only [check,Bool.and_eq_true,Option.any_eq_true] at ok
  induction path with
  | start h =>
    obtain ⟨fs,hit,facts⟩ := ok.1
    exact ⟨fs,hit,(entails facts).trans h⟩
  | more _ edge change ih =>
    obtain ⟨fs,hit,consistent⟩ := ih
    have localOK := found ok.2 hit
    simp only [row,Bool.and_eq_true,List.all_eq_true,Option.any_eq_true] at localOK
    obtain ⟨out,seen,stable⟩ := localOK.2 _ (narrow consistent edge)
    exact ⟨out,seen,(entails stable).trans ((advance consistent).trans change)⟩

theorem value {k : Loc} {v : Word} (ok : check f marks entry tree = true)
    (path : Run f marks entry i s) (fact : (get tree i).bind (fun fs => bank fs k) = some v) :
    s k = some v := by
  obtain ⟨fs,seen,stable⟩ := invariant ok path
  rw [seen] at fact
  exact stable k v fact

end SoraSwap.CodeValues
