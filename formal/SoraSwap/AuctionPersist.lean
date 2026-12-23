/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionReads

/-!
EpochAuction.close_current_epoch and persist_current_epoch_state.
The five arguments are symbolic handles. Storage writes are ordered,
and each archive value is decoded from the most recent scalar write.
-/
namespace SoraSwap.AuctionPersist

open AuctionSettlement (Epoch)

def closeWords : List Nat :=
  [0x201f1fa0, 0x311f0100, 0x311f0c10, 0x311f0618, 0x311f0720, 0x311f0828,
   0x311f0930, 0x311f1738, 0x311f1840, 0x201b0a00, 0x30181b00, 0x30171b08,
   0x30091b10, 0x30081b18, 0x30071b20, 0x311f1848, 0x340a0001, 0x200b1f48,
   0x200c0001, 0x62010035, 0x200b0a00, 0x340a0029, 0x60000051, 0x311f1748,
   0x340a001e, 0x200b1f48, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a002a,
   0x60000051, 0x311f0948, 0x340a001e, 0x200b1f48, 0x200c0001, 0x62010035,
   0x200b0a00, 0x340a002b, 0x60000051, 0x311f0848, 0x340a001e, 0x200b1f48,
   0x200c0001, 0x62010035, 0x200b0a00, 0x340a002c, 0x60000051, 0x311f0748,
   0x340a0001, 0x200b1f48, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a002d,
   0x60000051, 0x341c0018, 0x311f1c48, 0x340a0001, 0x200b1f48, 0x200c0001,
   0x62010035, 0x200b0a00, 0x340a0000, 0x60000051, 0x200a0000, 0x350b002e,
   0x200c1f50, 0x350d0004, 0x46010a1b, 0x20160000, 0x301d1f10, 0x311d1600,
   0x200a1d00, 0x350b0004, 0x30061f18, 0x30071f20, 0x30081f28, 0x30091f30,
   0x30171f38, 0x30181f40, 0x30011f00, 0x201f1f60, 0x48000100]
def persistWords : List Nat :=
  [0x201f1fc0, 0x311f0c08, 0x311f0810, 0x311f0918, 0x311f1720, 0x311f1828,
   0x340a003f, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08,
   0x200a1500, 0x340b0006, 0x6201010e, 0x410a0002, 0x46000092, 0x340a003f,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30180a08, 0x340a0000,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30170a08, 0x311f1830,
   0x340a0001, 0x200b1f30, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a0046,
   0x60000056, 0x20180a00, 0x311f1730, 0x340a0001, 0x200b1f30, 0x200c0001,
   0x62010035, 0x200b0a00, 0x200a1800, 0x60000051, 0x340a003f, 0x60000050,
   0x200b0a00, 0x340a0001, 0x62010036, 0x30180a08, 0x340a0029, 0x60000050,
   0x200b0a00, 0x340a0001, 0x62010036, 0x30170a08, 0x311f1830, 0x340a0001,
   0x200b1f30, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a004c, 0x60000056,
   0x20180a00, 0x311f1730, 0x340a0001, 0x200b1f30, 0x200c0001, 0x62010035,
   0x200b0a00, 0x200a1800, 0x60000051, 0x340a003f, 0x60000050, 0x200b0a00,
   0x340a0001, 0x62010036, 0x30180a08, 0x340a002a, 0x60000050, 0x200b0a00,
   0x340a001e, 0x62010036, 0x30170a08, 0x311f1830, 0x340a0001, 0x200b1f30,
   0x200c0001, 0x62010035, 0x200b0a00, 0x340a004d, 0x60000056, 0x20180a00,
   0x311f1730, 0x340a001e, 0x200b1f30, 0x200c0001, 0x62010035, 0x200b0a00,
   0x200a1800, 0x60000051, 0x340a003f, 0x60000050, 0x200b0a00, 0x340a0001,
   0x62010036, 0x30180a08, 0x340a002b, 0x60000050, 0x200b0a00, 0x340a001e,
   0x62010036, 0x30170a08, 0x311f1830, 0x340a0001, 0x200b1f30, 0x200c0001,
   0x62010035, 0x200b0a00, 0x340a004e, 0x60000056, 0x20180a00, 0x311f1730,
   0x340a001e, 0x200b1f30, 0x200c0001, 0x62010035, 0x200b0a00, 0x200a1800,
   0x60000051, 0x340a003f, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036,
   0x30180a08, 0x340a002c, 0x60000050, 0x200b0a00, 0x340a001e, 0x62010036,
   0x30170a08, 0x311f1830, 0x340a0001, 0x200b1f30, 0x200c0001, 0x62010035,
   0x200b0a00, 0x340a004f, 0x60000056, 0x20180a00, 0x311f1730, 0x340a001e,
   0x200b1f30, 0x200c0001, 0x62010035, 0x200b0a00, 0x200a1800, 0x60000051,
   0x20160000, 0x301d1f08, 0x311d1600, 0x200a1d00, 0x350b0004, 0x30081f10,
   0x30091f18, 0x30171f20, 0x30181f28, 0x201f1f40, 0x48000100]

def program (pc : Nat) : Option Nat :=
  if pc < 783 then none
  else if pc < 3438 then closeWords[pc-783]?
  else persistWords[pc-3438]?

inductive Field where
  | status | tick | matched | bids | asks | slot
  deriving DecidableEq, Repr

inductive Path where
  | current (field : Field)
  | byId (field : Field)
  deriving DecidableEq, Repr

inductive Symbol where
  | epoch | tick | matched | bids | asks | slot | closed
  deriving DecidableEq, Repr

def schema : Symbol → Nat
  | .matched | .bids | .asks => 30
  | _ => 1

def currentField : Nat → Option Field
  | 0 => some .status
  | 41 => some .tick
  | 42 => some .matched
  | 43 => some .bids
  | 44 => some .asks
  | 45 => some .slot
  | _ => none

def archiveField : Nat → Option Field
  | 70 => some .status
  | 76 => some .tick
  | 77 => some .matched
  | 78 => some .bids
  | 79 => some .asks
  | _ => none

inductive Cell where
  | raw (n : Nat) | address (p : Nat) | saved (r : Nat) | link (pc : Nat)
  | literal (i : Nat) | input | output | unset | path (f : Field)
  | value (x : Symbol) | encoded (x : Symbol) | decoded (x : Symbol)
  deriving DecidableEq, Repr

structure Journal where
  writes : List (Path × Symbol)
  reads : List (Option Field)
  calls : List Nat
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  regs : Nat → Cell
  mem : Nat → Cell
  out : Cell
  positive : Bool
  events : Journal

-- Frames [64,160) and [0,64). Each callable has a one-word Unit result.
def start (positive : Bool) : State :=
  ⟨783, fun r => match r with
    | 10 => .input
    | 11 => .raw 5
    | 12 => .output
    | 13 => .raw 1
    | 31 => .address 160
    | _ => .saved r,
    fun _ => .unset, .unset, positive, ⟨[],[],[]⟩⟩

def reg (s : State) (r : Nat) := if r = 0 then Cell.raw 0 else s.regs r

def put (s : State) (r : Nat) (v : Cell) : State :=
  {s with regs := fun k => if k = r then v else s.regs k}

def argument : Nat → Option Symbol
  | 0 => some .tick
  | 8 => some .matched
  | 16 => some .bids
  | 24 => some .asks
  | 32 => some .slot
  | _ => none

def load (s : State) (src z : Nat) : Option Cell := do
  match reg s src with
  | .input => return .value (← argument z)
  | .decoded x => if z = 8 then some (.value x) else none
  | .address p =>
    let k ← AuctionReads.displacement p z
    if k ≥ 160 ∨ k % 8 ≠ 0 ∨ s.mem k = .unset then none
    return s.mem k
  | _ => none

def store (s : State) (dst src z : Nat) : Option State := do
  match reg s dst with
  | .output =>
    if z ≠ 0 ∨ s.out ≠ .unset then none
    return {s with out := reg s src}
  | .address p =>
    let k ← AuctionReads.displacement p z
    if k ≥ 160 ∨ k % 8 ≠ 0 then none
    return {s with mem := fun i => if i = k then reg s src else s.mem i}
  | _ => none

-- Reverse chronological order while executing. A scalar lookup reads
-- the most recent write to that field. EpochId alone comes from storage.
def host (s : State) (w : Nat) : Option State := do
  let a := reg s 10
  let b := reg s 11
  let j := {s.events with calls := w :: s.events.calls}
  let t := {s with events := j}
  match w with
  | 0x62010035 =>
    let .address p := b | none
    let .value v := s.mem p | none
    if p ≥ 160 ∨ p % 8 ≠ 0 ∨ reg s 12 ≠ .raw 1 ∨ a ≠ .literal (schema v) then none
    return put t 10 (.encoded v)
  | 0x62010036 =>
    let .encoded v := b | none
    if a ≠ .literal (schema v) then none
    return put t 10 (.decoded v)
  | 0x60000056 =>
    let .literal i := a | none
    if b ≠ .encoded .epoch then none
    return put t 10 (.path (← archiveField i))
  | 0x60000050 =>
    let .literal i := a | none
    if i = 63 then
      return put {s with events := {j with reads := none :: j.reads}} 10 (.encoded .epoch)
    let f ← currentField i
    let v ← j.writes.lookup (.current f)
    return put {s with events := {j with reads := some f :: j.reads}} 10 (.encoded v)
  | 0x60000051 =>
    let .encoded v := b | none
    let path ← match a with
      | .literal i => (currentField i).map Path.current
      | .path f => some (Path.byId f)
      | _ => none
    return put {s with events := {j with writes := (path,v) :: j.writes}} 10 .unset
  | 0x6201010e =>
    if a ≠ .value .epoch ∨ b ≠ .literal 6 then none
    return put t 10 (.raw s.positive.toNat)
  | _ => none

def step (s : State) (w : Nat) : Option State := do
  let t := {s with pc := s.pc+1}
  let op := w / 16777216
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  let imm := w % 65536
  match op with
  | 0x20 =>
    if z = 0 then return put t x (reg s y)
    if y = 0 ∧ z < 128 then return put t x (.raw z)
    let .address p := reg s y | none
    return put t x (.address (← AuctionReads.displacement p z))
  | 0x30 => return put t x (← load s y z)
  | 0x31 => store t x y z
  | 0x34 => return put t x (if imm = 24 then .value .closed else .literal imm)
  | 0x35 =>
    match imm with
    | 4 => return put t x (.raw 1)
    | 46 => return put t x (.raw 0)
    | _ => none
  | 0x41 =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if z ≥ 128 then none
    if a ≠ b then return {s with pc := s.pc+z}
    return t
  | 0x46 =>
    let dst ← AuctionLoop.target s.pc w x
    if x = 0 then return {s with pc := dst}
    if x ≠ 1 ∨ dst ≠ 3438 ∨ reg s 31 ≠ .address 64 ∨ reg s 10 ≠ .raw 0 ∨
        reg s 11 ≠ .raw 0 ∨ reg s 12 ≠ .address 144 ∨ reg s 13 ≠ .raw 1 then none
    return put {s with pc := dst} 1 (.link t.pc)
  | 0x48 =>
    if w ≠ 0x48000100 ∨ reg s 1 ≠ .link 852 ∨ reg s 31 ≠ .address 64 ∨
        reg s 10 ≠ .address 144 ∨ reg s 11 ≠ .raw 1 ∨ s.mem 144 ≠ .raw 0 then none
    return {s with pc := 852}
  | _ => host t w

def execute (atPC : Nat → Option Nat) (s : State) : Nat → Option Journal
  | 0 => none
  | n+1 => do
    let w ← atPC s.pc
    if s.pc = 865 then
      if w ≠ 0x48000100 ∨ reg s 31 ≠ .address 160 ∨ reg s 10 ≠ .output ∨
          reg s 11 ≠ .raw 1 ∨ s.out ≠ .raw 0 ∨
          ![1,2,3,4,5,6,7,8,9,23,24].all (fun i => reg s i == .saved i) then none
      return ⟨s.events.writes.reverse,s.events.reads.reverse,s.events.calls.reverse⟩
    execute atPC (← step s w) n

def trace (atPC : Nat → Option Nat) (positive : Bool) :=
  execute atPC (start positive) 256

def direct : List (Path × Symbol) :=
  [(.current .tick,.tick), (.current .matched,.matched), (.current .bids,.bids),
   (.current .asks,.asks), (.current .slot,.slot), (.current .status,.closed)]

def history : List (Path × Symbol) :=
  [(.byId .status,.closed), (.byId .tick,.tick), (.byId .matched,.matched),
   (.byId .bids,.bids), (.byId .asks,.asks)]

def calls (positive : Bool) :=
  (List.replicate 6 [0x62010035,0x60000051]).flatten ++
    [0x60000050,0x62010036,0x6201010e] ++
    if positive then
      (List.replicate 5 [0x60000050,0x62010036,0x60000050,0x62010036,
        0x62010035,0x60000056,0x62010035,0x60000051]).flatten
    else []

def expected (positive : Bool) : Journal :=
  ⟨direct ++ if positive then history else [],
    [none] ++ if positive then [none,some .status,none,some .tick,none,some .matched,
      none,some .bids,none,some .asks] else [],
    calls positive⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem shape (positive : Bool) : trace program positive = some (expected positive) := by
  cases positive <;> decide +kernel

set_option maxHeartbeats 240000

-- Only state encoding, decoding, reads, writes, key construction and
-- the integer comparison are admitted. In particular no ledger call.
def stateCall (w : Nat) :=
  [0x62010035,0x62010036,0x60000050,0x60000051,0x60000056,0x6201010e].contains w

private theorem calls_checked (positive : Bool) :
    (calls positive).all stateCall = true ∧
      (calls positive).length = if positive then 55 else 15 := by
  cases positive <;> decide +kernel

theorem state_only (positive : Bool) :
    (trace program positive).map (fun j => (j.calls.all stateCall,j.calls.length)) =
      some (true,if positive then 55 else 15) := by
  rw [shape]
  exact congrArg some (Prod.ext (calls_checked positive).1 (calls_checked positive).2)

inductive Key where
  | current (field : Field)
  | archive (id : Int) (field : Field)
  deriving DecidableEq, Repr

inductive Datum where
  | integer (n : Int)
  | quantity (q : Nat)
  deriving DecidableEq, Repr

abbrev Write := Key × Datum

def instantiate (id : Int) (e : Epoch) (now : Nat) (item : Path × Symbol) : Write :=
  let k := match item.1 with
    | .current f => Key.current f
    | .byId f => Key.archive id f
  let v := match item.2 with
    | .tick => Datum.integer e.tick
    | .matched => Datum.quantity e.matched
    | .bids => Datum.quantity e.bids
    | .asks => Datum.quantity e.asks
    | .slot => Datum.integer now
    | .closed => Datum.integer 2
    | .epoch => Datum.integer id
  (k,v)

def run (id : Int) (e : Epoch) (now : Nat) : Option (List Write) :=
  (trace program (decide (id > 0))).map fun j => j.writes.map (instantiate id e now)

def writes (id : Int) (e : Epoch) (now : Nat) : List Write :=
  [(.current .tick,.integer e.tick),(.current .matched,.quantity e.matched),
   (.current .bids,.quantity e.bids),(.current .asks,.quantity e.asks),
   (.current .slot,.integer now),(.current .status,.integer 2)] ++
  if id > 0 then
    [(.archive id .status,.integer 2),(.archive id .tick,.integer e.tick),
     (.archive id .matched,.quantity e.matched),(.archive id .bids,.quantity e.bids),
     (.archive id .asks,.quantity e.asks)]
  else []

theorem ordered (id : Int) (e : Epoch) (now : Nat) :
    run id e now = some (writes id e now) := by
  unfold run
  rw [shape]
  by_cases h : id > 0
  · simp only [h,decide_true,writes,ite_true]
    rfl
  simp only [h,decide_false,writes,ite_false]
  rfl

abbrev Store := Key → Option Datum

def applyWrites (before : Store) (xs : List Write) : Store :=
  xs.foldl (fun s x k => if k = x.1 then some x.2 else s k) before

def commit (before : Store) (id : Int) (e : Epoch) (now : Nat) :=
  applyWrites before (writes id e now)

theorem posted (before : Store) (id : Int) (e : Epoch) (now : Nat) :
    (run id e now).map (applyWrites before) = some (commit before id e now) := by
  rw [ordered]
  rfl

def closedField (e : Epoch) (now : Nat) : Field → Datum
  | .tick => .integer e.tick
  | .matched => .quantity e.matched
  | .bids => .quantity e.bids
  | .asks => .quantity e.asks
  | .slot => .integer now
  | .status => .integer 2

theorem current (before : Store) (id : Int) (e : Epoch) (now : Nat) (field : Field) :
    commit before id e now (.current field) = some (closedField e now field) := by
  unfold commit writes
  split <;> cases field <;> rfl

theorem archived (before : Store) (id : Int) (e : Epoch) (now : Nat) (field : Field)
    (positive : 0 < id) (allowed : field ≠ .slot) :
    commit before id e now (.archive id field) = some (closedField e now field) := by
  unfold commit writes
  rw [ite_eq_left positive]
  cases field <;> first | contradiction | simp [applyWrites,closedField]

theorem unchanged (before : Store) (id other : Int) (e : Epoch) (now : Nat) (field : Field)
    (outside : other ≠ id ∨ id ≤ 0 ∨ field = .slot) :
    commit before id e now (.archive other field) = before (.archive other field) := by
  by_cases pos : id > 0
  · rcases outside with h|h|h
    · simp [commit,writes,pos,applyWrites,h]
    · omega
    · subst field
      simp [commit,writes,pos,applyWrites]
  simp [commit,writes,pos,applyWrites]

-- Scales are queried independently by the settlement caller.
def readFields (s : Store) (path : Field → Key) (base quote : Option (Fin 29)) :
    Option Epoch := do
  let .integer status ← s (path .status) | none
  let .integer tick ← s (path .tick) | none
  let .quantity volume ← s (path .matched) | none
  let .quantity bids ← s (path .bids) | none
  let .quantity asks ← s (path .asks) | none
  return ⟨status.toNat,tick.toNat,volume,bids,asks,base,quote⟩

def readArchive (s : Store) (id : Int) := readFields s (.archive id)

theorem recovered (before : Store) (id : Int) (e : Epoch) (now : Nat) (positive : 0 < id) :
    readArchive (commit before id e now) id e.baseScale e.quoteScale =
      some {e with status := 2} := by
  simp [readArchive,readFields,archived before id e now _ positive,closedField]

theorem independent (before : Store) (id other : Int) (e : Epoch) (now : Nat)
    (h : other ≠ id) :
    readArchive (commit before id e now) other = readArchive before other := by
  funext base quote
  have same (f : Field) := unchanged before id other e now f (.inl h)
  simp only [readArchive,readFields,same]

structure Closure where
  id : Int
  epoch : Epoch
  now : Nat

def commitAll (s : Store) (xs : List Closure) :=
  xs.foldl (fun t x => commit t x.id x.epoch x.now) s

theorem later (before : Store) (id : Int) (xs : List Closure)
    (distinct : ∀ x ∈ xs, x.id ≠ id) :
    readArchive (commitAll before xs) id = readArchive before id := by
  induction xs generalizing before with
  | nil => rfl
  | cons x xs ih =>
    have tail : ∀ y ∈ xs, y.id ≠ id := fun y h => distinct y (List.mem_cons_of_mem _ h)
    have ne := (distinct x (by simp)).symm
    exact (ih _ tail).trans (independent before x.id id x.epoch x.now ne)

theorem retained (before : Store) (id : Int) (e : Epoch) (now : Nat) (positive : 0 < id)
    (xs : List Closure) (distinct : ∀ x ∈ xs, x.id ≠ id) :
    readArchive (commitAll (commit before id e now) xs) id e.baseScale e.quoteScale =
      some {e with status := 2} := by
  rw [later _ _ _ distinct]
  exact recovered before id e now positive

end SoraSwap.AuctionPersist
