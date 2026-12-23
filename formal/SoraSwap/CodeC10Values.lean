/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Literals
import SoraSwap.CodeValues

/-!
Inductive facts for C10 activation frames. Decode the complete word before
interpreting any operand. The certificate gives a lower bound on what is
known at each PC. Unknown conditions keep both successors. A private call
summarizes a normal return under the same ABI as CodeFacts.call.
-/
namespace SoraSwap.CodeC10Values
open CodeC10Image (File text)
open CodeC10Control (instruction)
open CodeC10Word (decode Inst)
open CodeFlow (fetch edges)
open CodeValues (Presence aligned alternatives Tree get all found)
open CodeFacts (Loc Word Bank Facts Query read reg add equal choose unknown call Extends
  bank satisfies entails)

def address (base : Word) (off : Int) : Query Loc :=
  match base with
  | .frame n =>
    let dest := (n : Int) + off
    if 0 ≤ dest ∧ dest < 2^64 then pure (.stack dest.toNat) else unknown
  | .output => if 0 ≤ off then pure (.out off.toNat) else unknown
  | .box i => if off = 0 ∨ off = 8 then pure (.heap i off.toNat) else unknown
  | _ => unknown

def load (base : Word) (off : Int) : Query Word :=
  match base with
  | .table =>
    if 0 ≤ off ∧ off % 8 = 0 then pure (.param (off.toNat/8)) else unknown
  | .unpack schema (.raw key _) => if off = 8 then pure (.value schema key) else unknown
  | _ => do let k ← address base off; read k

def compute (f : File) : Inst → Query Word
  | .literal 0x34 _ i =>
    if CodeC10Literals.Within f i ∧ CodeC10Literals.kind f i = 0 then pure (.lit i) else unknown
  | .literal 0x35 _ i =>
    match CodeC10Literals.scalar f i with
    | some n => pure (.num n)
    | none => unknown
  | .immediate 0x30 _ x n => do load (← reg x) n
  | .immediate 0x20 _ x n => do
    if n < 0 then unknown else add (← reg x) n.toNat
  | .three 1 _ x y => do
    let .num n ← reg y | unknown
    add (← reg x) n
  | .three op _ x y => do
    if op = 0x0e ∨ op = 0x0f then
      let test ← equal (← reg x) (← reg y)
      pure (choose (test == (op == 0x0e)))
    else unknown
  | _ => unknown

def store (value base : Nat) (off : Int) (k : Loc) : Query Word :=
  match k with
  | .reg _ => read k
  | _ => do
    let dest ← address (← reg base) off
    if !(aligned dest && aligned k) then unknown
    else if dest = k then reg value
    else read k

/-- The host may clobber r10–r15. Outside those registers only allocation
invalidates a tracked location. Each box site is used once per activation.
The read-presence mask records the assumed result of a storage lookup. -/
def host (pc id : Nat) (present : Option Bool) (k : Loc) : Query Word :=
  match k with
  | .reg r =>
    if r < 10 ∨ 15 < r then read k
    else if r ≠ 10 then unknown
    else match id with
    | 0xa4 => pure .authority
    | 0x50 => do
      if present = some false then pure (.num 0)
      else pure (.raw (← reg 10) present)
    | 0x56 => do
      let .lit key ← reg 10 | unknown
      pure (.path key (← reg 11))
    | 0x10035 => do
      let .lit schema ← reg 10 | unknown
      let .num 1 ← reg 12 | unknown
      pure (.encode schema (← load (← reg 11) 0))
    | 0x10036 => do
      let .lit schema ← reg 10 | unknown
      pure (.unpack schema (← reg 11))
    | 0xf0 => do
      let .num 16 ← reg 10 | unknown
      pure (.box pc)
    | _ => unknown
  | .heap site _ => if id = 0xf0 ∧ pc = site then unknown else read k
  | _ => read k

def effect (f : File) (marks : Presence) (i : Nat) (k : Loc) : Query Word :=
  match decode (fetch (text f) i) with
  | none => unknown
  | some ins =>
    match CodeC10Control.project i ins with
    | .call dst => call dst k
    | .host 0xa9 => unknown
    | .host id => host i id (marks.lookup i) k
    | .next =>
      match ins with
      | .store v b n => store v b n k
      | .three _ d .. | .two _ d .. | .immediate _ d .. | .rotate _ d .. | .literal _ d .. =>
        if k = .reg d then compute f ins else read k
      | _ => unknown
    | .bad => unknown
    | _ => read k

def step (f : File) (marks : Presence) (i : Nat) (s : Bank) : Bank :=
  fun k => (effect f marks i k).run s

def taken (w : Nat) : Query Bool := do
  let some (.branch op x y _) := decode w | unknown
  let test ← equal (← reg x) (← reg y)
  if op == 0x40 then pure test
  else if op == 0x41 then pure (!test)
  else unknown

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

abbrev initial := CodeValues.initial

/-- Start just after the checked frame allocation. A forgotten result
    may become any symbolic word at the next instruction. -/
inductive Run (f : File) (marks : Presence) (entry : Nat) : Nat → Bank → Prop
  | start {s : Bank} : Extends initial s → Run f marks entry entry s
  | more {i j : Nat} {s t : Bank} : Run f marks entry i s → j ∈ next f i s →
      Extends (step f marks i s) t → Run f marks entry j t

/-- A nested contract may write through its output pointer. The sparse
checker rejects those frames. CodeC10Router handles pool returns. -/
def row (f : File) (marks : Presence) (tree : Tree) (i : Nat) (fs : Facts) :=
  i < (text f).size && CodeFlow.admitted (instruction (text f) i) &&
    decide (instruction (text f) i ≠ .host 0xa9) &&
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

end SoraSwap.CodeC10Values
