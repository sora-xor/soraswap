/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinding
import SoraSwap.CodePassage

/-!
Symbolic words before operand selection. Frame, input, output and
allocation addresses are disjoint. Every allocation site has its own
two-word box. Only the acyclic activations listed in CodeRecipes use
the box model. Host results outside the tracked operations may vary.
-/
namespace SoraSwap.CodeFacts

inductive Word where
  | num (n : Nat)
  | lit (index : Nat)
  | param (index : Nat)
  | authority
  | table
  | frame (off : Nat)
  | output
  | box (site : Nat)
  | encode (schema : Nat) (key : Word)
  | path (name : Nat) (key : Word)
  | raw (key : Word) (present : Option Bool)
  | unpack (schema : Nat) (record : Word)
  | value (schema : Nat) (key : Word)
  | pair (head tail : Word)
  | result (target size index : Nat) (args : Word)
  deriving DecidableEq, Repr

inductive Loc where
  | reg (r : Nat)
  | stack (offset : Nat)
  | out (offset : Nat)
  | heap (site offset : Nat)
  deriving DecidableEq, Repr

abbrev Bank := Loc → Option Word
abbrev Facts := List (Loc × Word)
def bank (fs : Facts) : Bank := fun k => fs.lookup k

/-- None leaves the corresponding value unconstrained. -/
def Extends (a b : Bank) := ∀ k v, a k = some v → b k = some v

theorem Extends.trans {a b c : Bank} (ab : Extends a b) (bc : Extends b c) :
    Extends a c :=
  fun k v h => bc k v (ab k v h)

def satisfies (s : Bank) (fs : Facts) :=
  fs.all fun p => decide (s p.1 = some p.2)

theorem entails {s : Bank} {fs : Facts} (h : satisfies s fs = true) : Extends (bank fs) s := by
  intro k v hit
  have mem : (k,v) ∈ fs := by
    clear h
    induction fs with
    | nil => contradiction
    | cons p rest ih =>
      rcases p with ⟨l,w⟩
      by_cases eq : k = l
      · subst l
        simp [bank] at hit
        simp [hit]
      · exact List.mem_cons_of_mem _ (ih (by simpa [bank,List.lookup,show (k == l) = false by simp [eq]] using hit))
  exact of_decide_eq_true (List.all_eq_true.mp h _ mem)

/-- A successful read is stable under any extension of the known words. -/
structure Query (α : Type) where
  run : Bank → Option α
  stable : ∀ {a b}, Extends a b → ∀ v, run a = some v → run b = some v

variable {α β : Type}
def constant (v : α) : Query α := ⟨fun _ => some v,fun _ _ h => h⟩
def unknown : Query α := ⟨fun _ => none,fun _ _ h => h⟩
def read (k : Loc) : Query Word := ⟨fun s => s k,fun h => h k⟩
def thenRead (q : Query α) (f : α → Query β) : Query β where
  run := fun s => (q.run s).bind fun x => (f x).run s
  stable := by
    intro a b h v eq
    obtain ⟨x,hx,hv⟩ := Option.bind_eq_some_iff.mp eq
    exact Option.bind_eq_some_iff.mpr ⟨x,q.stable h x hx,(f x).stable h v hv⟩

instance : Pure Query where pure := constant
instance : Bind Query where bind := thenRead

def reg (r : Nat) : Query Word := if r == 0 then pure (.num 0) else read (.reg r)

def address (base : Word) (off : Nat) : Query Loc :=
  match base with
  | .frame n =>
    if off < 128 then pure (.stack (n + off))
    else if 256 ≤ n + off then pure (.stack (n + off - 256)) else unknown
  | .output => if off < 128 then pure (.out off) else unknown
  | .box i => if off = 0 ∨ off = 8 then pure (.heap i off) else unknown
  | _ => unknown

def load (base : Word) (off : Nat) : Query Word :=
  match base with
  | .table => if off < 128 ∧ off % 8 = 0 then pure (.param (off/8)) else unknown
  | .unpack schema (.raw key _) => if off = 8 then pure (.value schema key) else unknown
  | _ => do let k ← address base off; read k

def add (base : Word) (n : Nat) : Query Word :=
  if n = 0 then pure base
  else match base with
    | .num a => pure (.num ((a + n) % 2^64))
    | .frame a => if a + n < 2^64 then pure (.frame (a + n)) else unknown
    | _ => unknown

def zero : Word → Query Bool
  | .num n => pure (n == 0)
  | .raw _ (some present) => pure (!present)
  | _ => unknown

def equal (x y : Word) : Query Bool :=
  match x,y with
  | .num 0,b => zero b
  | a,.num 0 => zero a
  | .num a,.num b => pure (a == b)
  | _,_ => unknown

def choose (b : Bool) : Word := if b then .num 1 else .num 0

def arguments (offset : Nat) : Nat → Query Word
  | 0 => pure (.num 0)
  | n+1 => do
    let first ← read (.stack offset)
    let rest ← arguments (offset+8) n
    pure (.pair first rest)

def args : Query Word := do
  let .num n ← reg 11 | unknown
  if n > 8 then unknown else
    if n == 0 then pure (.num 0) else do
      let .frame off ← reg 10 | unknown
      arguments off n

def calleeSaved (r : Nat) :=
  (2 ≤ r && r ≤ 9) || r == 23 || r == 24 || r == 31

/-- A private call runs to return, preserving the indicated registers
    and all memory outside its result buffer. Capture all input words
    before updating the result buffer. -/
def call (target : Nat) (k : Loc) : Query Word :=
  match k with
  | .reg r => if calleeSaved r then read k else unknown
  | .stack off => do
    let .frame first ← reg 12 | unknown
    let .num size ← reg 13 | unknown
    if first % 8 != 0 || off % 8 != 0 then unknown
    else if off < first ∨ first + 8*size ≤ off then read k
    else do
      let actual ← args
      pure (.result target size ((off-first)/8) actual)
  | _ => read k

/-- The named host operations used in the derivations. Other service
    outputs in r10 through r15 are forgotten. The model assumes the
    host does not overwrite private frame slots or previously allocated boxes. -/
def host (pc op : Nat) (present : Option Bool) (k : Loc) : Query Word :=
  match k with
  | .reg r =>
    if r < 10 ∨ 15 < r then read k
    else if r != 10 then unknown
    else if op == 0x600000a4 then pure .authority
    else if op == 0x60000050 then
      if present == some false then pure (.num 0)
      else do
        let key ← reg 10
        pure (.raw key present)
    else if op == 0x60000056 then do
      let .lit key ← reg 10 | unknown
      let part ← reg 11
      pure (.path key part)
    else if op == 0x62010035 then do
      let .lit schema ← reg 10 | unknown
      let p ← reg 11
      let .num 1 ← reg 12 | unknown
      let key ← load p 0
      pure (.encode schema key)
    else if op == 0x62010036 then do
      let .lit schema ← reg 10 | unknown
      let key ← reg 11
      pure (.unpack schema key)
    else if op == 0x600000f0 then do
      let .num 16 ← reg 10 | unknown
      pure (.box pc)
    else unknown
  | .heap site _ => if op == 0x600000f0 && pc == site then unknown else read k
  | _ => read k

end SoraSwap.CodeFacts
