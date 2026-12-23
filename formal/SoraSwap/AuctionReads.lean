/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionLoop

/-!
EpochAuction order reads. Trace the concrete words from the indexed
name lookup through the two private helper frames to nominal rejection,
an inactive/foreign skip, or the crossing call setup at 6204.
-/
namespace SoraSwap.AuctionReads

open AuctionScan (Table)
open AuctionSettlement (Epoch)
open AuctionTotals.Projection (Pair)
open AuctionErrors.Projection (Side Cause visit)

def abortWords : List Nat :=
  [0x600000e0, 0x200c0000, 0x200d0000, 0x200e0000, 0x200f0000, 0x60000004]
def existsWords : List Nat :=
  [0x201f1fc0, 0x311f0c08, 0x311f0810, 0x311f0918, 0x311f1720, 0x311f1828,
   0x201b0a00, 0x30181b00, 0x311f1830, 0x340a0007, 0x200b1f30, 0x200c0001,
   0x62010035, 0x200b0a00, 0x340a0008, 0x60000056, 0x60000050, 0x20160a00,
   0x20150000, 0x0f141615, 0x20170018, 0x23081401, 0x40080004, 0x200b1700,
   0x340a0003, 0x4600ffc2, 0x311f1830, 0x340a0007, 0x200b1f30, 0x200c0001,
   0x62010035, 0x200b0a00, 0x340a0009, 0x60000056, 0x60000050, 0x20160a00,
   0x20150000, 0x0f141615, 0x20180018, 0x23091401, 0x40090004, 0x200b1800,
   0x340a0003, 0x4600ffb0, 0x20160000, 0x301d1f08, 0x311d1600, 0x200a1d00,
   0x350b0004, 0x30081f10, 0x30091f18, 0x30171f20, 0x30181f28, 0x201f1f40,
   0x48000100]
def helper : List Nat :=
  [0x201f1fb0, 0x311f0100, 0x311f0c10, 0x311f0918, 0x311f1720, 0x311f1828,
   0x201b0a00, 0x30181b00, 0x311f1838, 0x200a1f38, 0x350b0004, 0x200c1f40,
   0x350d0004, 0x4601f4e9, 0x311f1830, 0x340a0007, 0x200b1f30, 0x200c0001,
   0x62010035, 0x200b0a00, 0x340a0009, 0x60000056, 0x60000050, 0x20180a00,
   0x20160000, 0x0f151816, 0x41150002]
def decodeEpoch : List Nat :=
  [0x200b1800, 0x340a0001, 0x62010036, 0x30180a08, 0x20170010, 0x200a1700,
   0x600000f0, 0x20160a00, 0x20150001, 0x31161500, 0x31161808, 0x20151600,
   0x30161500, 0x41160002]
def restoreEpoch : List Nat :=
  [0x30161508, 0x20141600, 0x301d1f10, 0x311d1400, 0x200a1d00, 0x350b0004,
   0x30091f18, 0x30171f20, 0x30181f28, 0x30011f00, 0x201f1f50, 0x48000100]
def indexWords : List Nat :=
  [0x351a005b, 0x011b1f1a, 0x311b0380, 0x340a0001, 0x351a003b, 0x010b1f1a,
   0x200c0001, 0x62010035, 0x200b0a00, 0x340a0053, 0x60000056, 0x60000050,
   0x20160a00, 0x20150000, 0x0f141615, 0x2005001c, 0x23061401, 0x40060004,
   0x200b0500, 0x340a0003, 0x4600e8c0, 0x351a005b, 0x011b1f1a, 0x311b0380,
   0x340a0001, 0x351a003b, 0x010b1f1a, 0x200c0001, 0x62010035, 0x200b0a00,
   0x340a0053, 0x60000056, 0x60000050, 0x20060a00, 0x20160000, 0x0f150616,
   0x41150002]
def decodeName : List Nat :=
  [0x200b0600, 0x340a0007, 0x62010036, 0x30060a08, 0x20050010, 0x200a0500,
   0x600000f0, 0x20160a00, 0x20150001, 0x31161500, 0x31160608, 0x20151600,
   0x30141500, 0x41140002]
def statusWords : List Nat :=
  [0x30141508, 0x20061400, 0x351a005b, 0x011b1f1a, 0x311b0680, 0x340a0007,
   0x351a003b, 0x010b1f1a, 0x200c0001, 0x62010035, 0x200b0a00, 0x340a0015,
   0x60000056, 0x60000050, 0x20050a00, 0x20140000, 0x0f130514, 0x41130002,
   0x46000087, 0x200b0500, 0x340a0001, 0x62010036, 0x30050a08, 0x20030010,
   0x200a0300, 0x600000f0, 0x20140a00, 0x20130001, 0x31141300, 0x31140508,
   0x20131400, 0x30141300, 0x41140002, 0x46000080, 0x30141308, 0x20121400,
   0x200a1200, 0x340b0002, 0x6201010a, 0x400a0002, 0x4600007b, 0x20140000,
   0x20111400, 0x40110002, 0x4600008f, 0x20140000, 0x20101400, 0x41100002,
   0x460000b2]
def activeWords : List Nat :=
  [0x20080010, 0x200a0800, 0x600000f0, 0x20160a00, 0x20150000, 0x31161500,
   0x20131600, 0x4600ff7f, 0x34120006, 0x4600ff82, 0x351a0058, 0x011d1f1a,
   0x311d0680, 0x351a003c, 0x010a1f1a, 0x350b0004, 0x351a0059, 0x010c1f1a,
   0x350d0004, 0x4601f322, 0x351a005a, 0x011b1f1a, 0x30081b80, 0x340a003f,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08, 0x200a0800,
   0x200b1500, 0x6201010a, 0x20110a00, 0x4600ff71]

def program (pc : Nat) : Option Nat :=
  if pc < 69 then if pc < 32 then none else abortWords[pc-32]?
  else if pc < 2895 then existsWords[pc-69]?
  else if pc < 2923 then helper[pc-2895]?
  else if pc < 2938 then decodeEpoch[pc-2923]?
  else if pc < 5964 then restoreEpoch[pc-2938]?
  else if pc < 6002 then indexWords[pc-5964]?
  else if pc < 6017 then decodeName[pc-6002]?
  else if pc < 6170 then statusWords[pc-6017]?
  else activeWords[pc-6170]?

inductive Field where
  | byIndex | status | owner | epoch | current
  deriving DecidableEq, Repr

-- Data provenance, including the only integer equality classes used.
inductive Value where
  | index | name | owner | active | inactive | same | other | current
  deriving DecidableEq, Repr

abbrev Reads := List (Field × Option Value)

inductive Cell where
  | raw (n : Nat)
  | address (off : Nat)
  | link (pc : Nat)
  | literal (i : Nat)
  | saved (r : Nat)
  | value (v : Value)
  | key (v : Value)
  | path (f : Field)
  | record (v : Value)
  | decoded (v : Value)
  | published
  | unset
  deriving DecidableEq, Repr

structure State where
  pc : Nat
  regs : Nat → Cell
  mem : Nat → Cell
  top : Nat
  pending : Reads
  last : Field

-- The loop frame is [144,352). The 80-byte and 64-byte callees
-- occupy [64,144) and [0,64). Temporary option allocations start at 352.
def start (reads : Reads) : State :=
  ⟨5964, fun i => if i = 31 then .address 144 else if i = 3 then .value .index else .saved i,
    fun _ => .unset, 352, reads, .byIndex⟩

def reg (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.regs i

def put (s : State) (i : Nat) (v : Cell) : State :=
  {s with regs := fun k => if k = i then v else s.regs k}

def displacement (p z : Nat) : Option Nat :=
  if z < 128 then some (p+z) else if p+z ≥ 256 then some (p+z-256) else none

def word : Nat → Option Nat
  | 4 => some 1
  | 59 => some 152
  | 60 => some 160
  | 88 => some 288
  | 89 => some 200
  | 90 => some 328
  | 91 => some 280
  | _ => none

def write (s : State) (base src z : Nat) : Option State := do
  let .address p := reg s base | none
  let k ← displacement p z
  if k % 8 ≠ 0 ∨ k ≥ s.top then none
  -- In the parent, only serialization scratch and the call tables are writable.
  if 144 ≤ k ∧ k < 352 ∧ k ≠ 296 ∧ k ≠ 304 ∧ k ≠ 344 then none
  return {s with mem := fun j => if j = k then reg s src else s.mem j}

def read (s : State) (base z : Nat) : Option Cell := do
  match reg s base with
  | .address p =>
    let k ← displacement p z
    if k % 8 ≠ 0 ∨ k ≥ s.top ∨ s.mem k = .unset then none else some (s.mem k)
  | .decoded v => if z = 8 then some (.value v) else none
  | _ => none

def schema : Value → Option Nat
  | .name => some 7
  | .owner => none
  | _ => some 1

def buildPath (a b : Cell) : Option Field :=
  match a,b with
  | .literal 83,.key .index => some .byIndex
  | .literal 21,.key .name => some .status
  | .literal 8,.key .name => some .owner
  | .literal 9,.key .name => some .epoch
  | _,_ => none

def compare (a b : Cell) : Option Nat :=
  match a,b with
  | .value .active,.literal 2 => some 1
  | .value .inactive,.literal 2 | .literal 6,.literal 2 => some 0
  | .value .same,.value .current => some 1
  | .value .other,.value .current => some 0
  | _,_ => none

def host (s : State) (w : Nat) : Option State := do
  let a := reg s 10
  let b := reg s 11
  match w with
  | 0x62010035 =>
    let .address p := b | none
    let .value v := s.mem p | none
    if p % 8 ≠ 0 ∨ p ≥ s.top ∨ reg s 12 ≠ .raw 1 ∨ a ≠ .literal (← schema v) then none
    return put s 10 (.key v)
  | 0x60000056 => return put s 10 (.path (← buildPath a b))
  | 0x60000050 =>
    let f ← match a with
      | .literal 63 => some Field.current
      | .path f => some f
      | _ => none
    let (g,v) :: more := s.pending | none
    if g ≠ f then none
    return put {s with pending := more, last := f} 10
      (match v with | none => .raw 0 | some x => .record x)
  | 0x62010036 =>
    let .record v := b | none
    if a ≠ .literal (← schema v) then none
    return put s 10 (.decoded v)
  | 0x6201010a => return put s 10 (.raw (← compare a b))
  | 0x600000f0 =>
    if a ≠ .raw 16 then none
    return put {s with top := s.top + 16} 10 (.address s.top)
  | 0x600000e0 =>
    if a ≠ .literal 3 then none
    return put s 10 .published
  | _ => none

def call (s : State) (dest : Nat) : Option State := do
  let (sp,input,output) ← match dest with
    | 2895 => some (144,304,344)
    | 69 => some (64,120,128)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address input ∨ reg s 12 ≠ .address output ∨
      reg s 11 ≠ .raw 1 ∨ reg s 13 ≠ .raw 1 ∨ s.mem input ≠ .value .name then none
  return put {s with pc := dest} 1 (.link s.pc)

def resume (s : State) : Option State := do
  let .link pc := reg s 1 | none
  let (sp,result) ← match pc with
    | 2909 => some (64,128)
    | 6190 => some (144,344)
    | _ => none
  if reg s 31 ≠ .address sp ∨ reg s 10 ≠ .address result ∨ reg s 11 ≠ .raw 1 then none
  if pc = 2909 then
    if s.mem result ≠ .raw 0 then none
  else if s.mem result ≠ .value .same ∧ s.mem result ≠ .value .other then none
  return {s with pc := pc}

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
    let .address base := reg s y | none
    return put t x (.address (← displacement base z))
  | 0x01 =>
    let .address p := reg s y | none
    let .raw d := reg s z | none
    return put t x (.address (p+d))
  | 0x30 => return put t x (← read s y z)
  | 0x31 => write t x y z
  | 0x34 => return put t x (.literal imm)
  | 0x35 => return put t x (.raw (← word imm))
  | 0x0f =>
    if reg s z ≠ .raw 0 then none
    match reg s y with
    | .record _ => return put t x (.raw 1)
    | .raw 0 => return put t x (.raw 0)
    | _ => none
  | 0x23 =>
    let .raw n := reg s y | none
    if z ≠ 1 ∨ n > 1 then none
    return put t x (.raw (1-n))
  | 0x40 | 0x41 =>
    let .raw a := reg s x | none
    let .raw b := reg s y | none
    if z ≥ 128 then none
    if op = 0x40 ↔ a = b then return {s with pc := s.pc + z}
    return t
  | 0x46 =>
    let dest ← AuctionLoop.target s.pc w x
    if x = 0 then return {s with pc := dest}
    if x = 1 then call t dest else none
  | 0x48 => if w = 0x48000100 then resume t else none
  | _ => host t w

inductive Exit where
  | abort (atRead : Field) (code : Nat)
  | skip
  | cross
  deriving DecidableEq, Repr

def execute (atPC : Nat → Option Nat) (s : State) : Nat → Option Exit
  | 0 => none
  | n+1 => do
    if s.pc = 6243 ∨ s.pc = 6204 then
      if !s.pending.isEmpty ∨ reg s 31 ≠ .address 144 ∨ reg s 6 ≠ .value .name ∨
          ![7,9,23,24].all (fun r => reg s r == .saved r) then none
      return if s.pc = 6243 then .skip else .cross
    let w ← atPC s.pc
    if w = 0x60000004 then
      let .raw code := reg s 11 | none
      if !s.pending.isEmpty ∨ reg s 10 ≠ .published ∨
          ![12,13,14,15].all (fun r => reg s r == .raw 0) then none
      return .abort s.last code
    execute atPC (← step s w) n

def trace (reads : Reads) := execute program (start reads) 256

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem missing_index : trace [(.byIndex,none)] = some (.abort .byIndex 28) := by decide


def named : Reads := [(.byIndex,some .name),(.byIndex,some .name)]
def live := named ++ [(.status,some .active)]
def owned := live ++ [(.owner,some .owner)]
def stored (v : Value) := owned ++ [(.epoch,some v),(.epoch,some v),(.current,some .current)]

theorem absent_status : trace (named ++ [(.status,none)]) = some .skip := by decide
theorem inactive : trace (named ++ [(.status,some .inactive)]) = some .skip := by decide
theorem missing_owner : trace (live ++ [(.owner,none)]) = some (.abort .owner 24) := by decide
theorem missing_epoch : trace (owned ++ [(.epoch,none)]) = some (.abort .epoch 24) := by decide
theorem foreign : trace (stored .other) = some .skip := by decide
theorem eligible : trace (stored .same) = some .cross := by decide


-- The older table gives the defaulted status. When zero, an independent
-- bit distinguishes a missing status record from an explicit zero.
def requests (t : Table) (absent : Nat → Bool) (key j : Nat) : Reads :=
  match t.name j with
  | none => [(.byIndex,none)]
  | some id =>
    if (t.slot id).status ≠ 1 then
      if (t.slot id).status = 0 ∧ absent id then named ++ [(.status,none)]
      else named ++ [(.status,some .inactive)]
    else if t.hasOwner id = false then live ++ [(.owner,none)]
    else match t.storedEpoch id with
    | none => owned ++ [(.epoch,none)]
    | some k => stored (if k = key then .same else .other)

-- Only the observed live registers are retained at the next boundary.
-- The order name in register 6 is passed separately to the continuation.
def keep (s : AuctionLoop.State) : AuctionLoop.State :=
  {s with
    regs := fun i => if i ∈ [7,9,23,24,31] then s.regs i else .unused
    frame := fun i => if i ∈ [152,160,200] then .unused else s.frame i}

abbrev Tail := Nat → AuctionLoop.Body

def body (t : Table) (absent : Nat → Bool) (key : Nat) (tail : Tail) : AuctionLoop.Body :=
  fun s => do
    let .int j := s.regs 3 | none
    let result ← trace (requests t absent key j)
    match t.name j, result with
    | none, .abort .byIndex 28 => return .error (.index j)
    | some id, .abort .owner 24 => return .error (.owner j id)
    | some id, .abort .epoch 24 => return .error (.epoch j id)
    | some _, .skip => return .ok (6243, keep s)
    | some id, .cross => tail id (keep s)
    | _, _ => none

open AuctionSettlement.Projection (capacity)
open AuctionLoop (Ready Supply)

def contribution (t : Table) (side : Side) (e : Epoch) (id : Nat) (a : Pair) : Pair :=
  let x := t.slot id
  if side id = 1 ∧ x.limit ≥ e.tick then (a.1 + capacity e {x with bid := true},a.2)
  else if side id = 2 ∧ x.limit ≤ e.tick then (a.1,a.2 + capacity e {x with bid := false})
  else a

/-- The remaining obligation starts at 6204 on an order in this epoch
    with a present name, owner and epoch and active status. -/
def Crossing (tail : Tail) (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :=
  ∀ first i id s a, t.first = some first → i < 64 → first+i < stop →
    t.name (first+i) = some id → (t.slot id).status = 1 →
    t.hasOwner id = true → t.storedEpoch id = some key →
    Ready s e first i a →
    ∃ pc u, tail id s = some (.ok (pc,u)) ∧ Ready u e first i a ∧
      Supply u a pc (contribution t side e id a)

variable {t : Table} {absent : Nat → Bool} {tail : Tail} {side : Side}
  {key stop first i j id : Nat} {e : Epoch} {s : AuctionLoop.State} {a : Pair}

private theorem preserved (ok : Ready s e first i a) : Ready (keep s) e first i a := by
  exact ok

private theorem skip_ok (ok : Ready s e first i a)
    (idx : s.regs 3 = .int j) (name : t.name j = some id)
    (skip : trace (requests t absent key j) = some .skip) :
    ∃ pc u, body t absent key tail s = some (.ok (pc,u)) ∧
      Ready u e first i a ∧ Supply u a pc a := by
  exact ⟨6243,keep s,by simp [body,idx,skip,name],preserved ok,Supply.skip⟩

theorem refined (cross : Crossing tail t side key stop e) :
    AuctionLoop.Faithful (body t absent key tail) t side key stop e := by
  intro first start i a s bound inRange ready idx
  cases name : t.name (first+i) with
  | none =>
    simp [visit,body,requests,idx,name,missing_index]
  | some id =>
    by_cases active : (t.slot id).status = 1
    · cases owner : t.hasOwner id with
      | false => simp [visit,body,requests,idx,name,active,owner,missing_owner]
      | true =>
        cases epoch : t.storedEpoch id with
        | none => simp [visit,body,requests,idx,name,active,owner,epoch,missing_epoch]
        | some k =>
          by_cases eq : k = key
          · subst k
            obtain ⟨pc,u,ht,hu,feed⟩ :=
              cross first i id (keep s) a start bound inRange name active owner epoch (preserved ready)
            have value : visit t side key e (first+i) a = .ok (contribution t side e id a) := by
              simp only [visit,name,active,ne_eq,not_true_eq_false,ite_false,owner,
                Bool.true_eq_false,epoch,contribution]
              split
              · rfl
              split <;> rfl
            rw [value]
            exact ⟨pc,u,by simp [body,idx,requests,name,active,owner,epoch,eligible,ht],hu,feed⟩
          · have skip : trace (requests t absent key (first+i)) = some .skip := by
              simp [requests,name,active,owner,epoch,eq,foreign]
            simp only [visit,name,active,ne_eq,not_true_eq_false,ite_false,owner,
              Bool.true_eq_false,epoch,eq,not_false_eq_true,ite_true]
            exact skip_ok ready idx name skip
    · have skip : trace (requests t absent key (first+i)) = some .skip := by
        simp only [requests,name,ite_eq_left active]
        split
        · exact absent_status
        · exact inactive
      simp only [visit,name,ite_eq_left active]
      exact skip_ok ready idx name skip

theorem linked (ctx : AuctionLoop.Context s e) (opt : s.regs 8 = .first t.first)
    (cross : Crossing tail t side key stop e) :
    AuctionLoop.execute stop (body t absent key tail) s =
      some (AuctionErrors.Projection.totals t side key stop e) :=
  AuctionLoop.linked ctx opt (refined cross)

theorem first_fault (ctx : AuctionLoop.Context s e) (opt : s.regs 8 = .first t.first)
    (cross : Crossing tail t side key stop e) (f : Cause) :
    AuctionLoop.execute stop (body t absent key tail) s = some (.error f) ↔
      AuctionErrors.Fault t stop f :=
  AuctionLoop.first_fault ctx opt (refined cross) f

end SoraSwap.AuctionReads
