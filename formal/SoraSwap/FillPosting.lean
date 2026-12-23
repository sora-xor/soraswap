/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillReader

/-!
The remainder of the compiled swap_direction fill loop, at the
boundary of the state syscalls and the private credit_bin_fee call.
The symbolic fields are data provenance labels, independent of values.
-/
namespace SoraSwap.FillPosting

def cursorInit : List Nat :=
  [0x20ed4000, 0x31efc040]
def baseCode : List Nat :=
  [0x313fc098, 0x34500006, 0x205fc098, 0x20600001, 0x60010035, 0x205a8000,
   0x34500012, 0x60000056, 0x20128000, 0x3147c098, 0x34500013, 0x205fc098,
   0x20600001, 0x60010035, 0x205a8000, 0x20508000, 0x60000051]
def quoteCode : List Nat :=
  [0x313fc098, 0x34500006, 0x205fc098, 0x20600001, 0x60010035, 0x205a8000,
   0x34500014, 0x60000056, 0x20428000, 0x31bfc098, 0x34500013, 0x205fc098,
   0x20600001, 0x60010035, 0x205a8000, 0x20520000, 0x60000051]
def callCode : List Nat :=
  [0x313fc0a0, 0x31c7c0a8, 0x30dfc028, 0x31dfc0b0, 0x2057c0a0, 0x35580008,
   0x2067c0c0, 0x35680001, 0x460fee2e]
def cursorSave : List Nat :=
  [0x20e9c000, 0x31efc040]

inductive Field where
  | index | increment | size | pointer | key | base | quote | fee | direction | active
  deriving DecidableEq, Repr

inductive Table where
  | base | quote
  deriving DecidableEq, Repr

inductive Cell where
  | number (n : Nat)
  | stack (offset : Nat)
  | field (x : Field)
  | schema (quantity : Bool)
  | name (t : Table)
  | encoded (x : Field)
  | path (t : Table) (k : Field)
  deriving DecidableEq, Repr

inductive Action where
  | set (t : Table) (k amount : Field)
  | call (pc : Int) (k amount dir : Field)
  deriving DecidableEq, Repr

abbrev Locations := List (Nat × Cell)

structure State where
  pc : Nat
  regs : Locations
  frame : Locations
  effects : List Action := []

def reg (s : State) (i : Nat) : Option Cell :=
  if i = 0 then some (.number 0) else s.regs.lookup i

def write (s : State) (i : Nat) (v : Cell) : State := {s with regs := (i,v) :: s.regs}

-- Literal slots for the C10 pool.
def ptr : Nat → Option Cell
  | 6 => some (.schema false)
  | 18 => some (.name .base)
  | 19 => some (.schema true)
  | 20 => some (.name .quote)
  | _ => none

def word : Nat → Option Nat
  | 1 => some 1
  | 8 => some 3
  | _ => none

/-- All accesses are aligned and inside the 224-byte caller frame. -/
def slot (s : State) (i : Nat) (delta : Int) : Option Nat := do
  let .stack off ← reg s i | none
  let address := Int.ofNat off + delta
  if address < 0 || address + 8 > 224 || address % 8 != 0 then none else some address.toNat

def quantity : Field → Bool
  | .base | .quote | .fee => true
  | _ => false

def encode (s : State) : Option State := do
  let .schema q ← reg s 10 | none
  let .stack off ← reg s 11 | none
  let .number 1 ← reg s 12 | none
  let .field v ← s.frame.lookup off | none
  if q = quantity v then some (write s 10 (.encoded v)) else none

def path (s : State) : Option State := do
  let .name t ← reg s 10 | none
  let .encoded x ← reg s 11 | none
  if quantity x then none else some (write s 10 (.path t x))

def update (s : State) : Option State := do
  let .path t k ← reg s 10 | none
  let .encoded v ← reg s 11 | none
  if quantity v then some {s with effects := s.effects ++ [.set t k v]} else none

/-- Observe the three word arguments at the call boundary. The result
    table must be the separate one-word slot at displacement 192. -/
def invoke (s : State) (atPC : Nat) (delta : Int) : Option State := do
  let .stack args ← reg s 10 | none
  let .number 3 ← reg s 11 | none
  let .stack 192 ← reg s 12 | none
  let .number 1 ← reg s 13 | none
  let .field k ← s.frame.lookup args | none
  let .field f ← s.frame.lookup (args+8) | none
  let .field dir ← s.frame.lookup (args+16) | none
  if args ≠ 160 then none else
    some {s with effects := s.effects ++ [.call (Int.ofNat atPC + delta) k f dir]}

def step (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  match ← CodeC10Word.decode w with
  | .immediate 0x20 x y z =>
    if z = 0 then return write t x (← reg s y)
    if y = 0 ∧ 0 ≤ z then return write t x (.number z.toNat)
    return write t x (.stack (← slot s y z))
  | .immediate 0x30 x y z => return write t x (← s.frame.lookup (← slot s y z))
  | .store value base z => return {t with frame := ((← slot s base z),(← reg s value)) :: s.frame}
  | .literal 0x34 x imm => return write t x (← ptr imm)
  | .literal 0x35 x imm => return write t x (.number (← word imm))
  | .jal 1 delta => invoke t s.pc delta
  | .syscall 0x56 => path t
  | .syscall 0x51 => update t
  | .syscall 0x10035 => encode t
  | _ => none

def entry : State :=
  ⟨6824,[(3,.field .index),(4,.field .increment),(5,.field .size),(6,.field .pointer),
    (7,.field .key),(8,.field .base),(23,.field .quote),(24,.field .fee),(31,.stack 0)],
    [(40,.field .direction)],[]⟩

def block := baseCode ++ quoteCode ++ callCode

def trace (code : List Nat) : Option (Nat × List Action × List Cell) := do
  let s ← code.foldlM step entry
  return (s.pc,s.effects,← [3,4,5,6,7,31].mapM (reg s))

def expected : List Action :=
  [.set .base .key .base, .set .quote .key .quote, .call 2304 .key .fee .direction]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem dispatch :
    trace block = some (6867,expected,[.field .index,.field .increment,.field .size,
      .field .pointer,.field .key,.stack 0]) := by decide

def save (code : List Nat) (pc regNo : Nat) (v : Field) : Option Cell := do
  let s : State := ⟨pc,[(regNo,.field v),(31,.stack 0)],[],[]⟩
  let t ← code.foldlM step s
  t.frame.lookup 64

theorem saves : save cursorInit 6806 21 .active = some (.field .active) ∧
    save cursorSave 6869 7 .key = some (.field .key) := by decide

open SwapExecution (Pool Write posted)
open SwapFees (Sides)

def value (w : Write) : Field → Option Nat
  | .base => some w.base
  | .quote => some w.quoteReserve
  | .fee => some w.fee
  | _ => none

/-- Interpret the two observed host effects at an arbitrary bin. The
    private call uses the separate credit model, with zero fee a no-op. -/
def applyAt (w : Write) (dir : Bool) (k : Int) (s : Sides) : Action → Option Sides
  | .set t .key f => do
    let n ← value w f
    let side := decide (t = .base)
    return fun a => if w.key = k ∧ a = side then {s a with reserve := n} else s a
  | .call 2304 .key f .direction => do
    let n ← value w f
    return fun a => if w.key = k ∧ a = dir then SwapFees.Allocation.credit (s a) n else s a
  | _ => none

def row (w : Write) (dir : Bool) (k : Int) (s : Sides) : Option (Int × Sides) := do
  let (_,actions,_) ← trace block
  let t ← actions.foldlM (applyAt w dir k) s
  let .field .key ← save cursorSave 6869 7 .key | none
  return (w.key,t)

theorem posting (w : Write) (dir : Bool) (k : Int) (s : Sides) :
    row w dir k s = some (w.key,if w.key = k then SwapFees.Allocation.write dir w s else s) := by
  unfold row
  rw [dispatch,saves.2]
  simp [expected,List.foldlM,applyAt,value]
  funext a
  by_cases h : w.key = k <;> cases dir <;> cases a <;> simp [h,SwapFees.Allocation.write]

def consumeAt (dir : Bool) (k : Int) :
    Int → Sides → List Write → Option (Int × Sides)
  | start,s,[] => some (start,s)
  | _,s,w :: ws => do
    let (next,t) ← row w dir k s
    consumeAt dir k next t ws

theorem ordered (dir : Bool) (k start : Int) (s : Sides) (ws : List Write) :
    consumeAt dir k start s ws = some (FillBuffer.cursor start ws,SwapFees.replay dir k ws s) := by
  induction ws generalizing start s with
  | nil => rfl
  | cons w ws ih =>
    rw [consumeAt,posting]
    simpa [SwapFees.replay,FillBuffer.cursor] using
      (ih w.key (if w.key = k then SwapFees.Allocation.write dir w s else s))

def project (m : FillHeap.Heap) (r : FillReader.Reg) (p : Pool)
    (s : SwapFees.Inventory) (k : Int) : Option (Int × Sides) := do
  let .field .active ← save cursorInit 6806 21 .active | none
  let ws ← FillReader.collect m r
  consumeAt p.cfg.baseInput k p.active (s k) ws

/-- Composition assumes the host's state operations implement the two
    modeled writes, the fee call succeeds according to Allocation.credit,
    and the caller frame, live handles and loop inputs survive the call. -/
theorem plan {b : Nat} {r : FillReader.Reg} (p : Pool) (amount : Nat)
    (region : FillHeap.Allocated b) (ptrOk : r 6 = .raw b) (old : FillHeap.Heap)
    (s : SwapFees.Inventory) :
    ∃ m, FillHeap.publish b (FillHeap.init b old) (posted p amount) = some m ∧
      ∀ k, project m r p s k =
        some (FillBuffer.cursor p.active (posted p amount),SwapFees.post p amount s k) := by
  obtain ⟨t,stored,read⟩ := FillReader.planned p amount region ptrOk old
  refine ⟨t,stored,fun k => ?_⟩
  unfold project
  rw [saves.1,read]
  exact ordered _ _ _ _ _

end SoraSwap.FillPosting
