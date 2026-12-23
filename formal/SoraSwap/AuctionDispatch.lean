/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionScales
import SoraSwap.AuctionEntry

/-! Concrete dispatch, argument order and trigger behavior of the manual
    and native auction close entrypoints. The interpreter records the
    private clearing and storage calls at their ABI boundaries. -/
namespace SoraSwap.AuctionDispatch

open AuctionClose.Projection (Grid Action blank)
open AuctionErrors.Projection (Cause invoke)
open AuctionSettlement (Epoch)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def activeCode : List Nat :=
  [0x201f1fd0, 0x311f0c08, 0x311f0910, 0x311f1718, 0x311f1820, 0x340a0000,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08, 0x200a1500,
   0x340b0002, 0x6201010a, 0x20160a00, 0x20180007, 0x23091601, 0x40090004,
   0x200b1800, 0x340a0003, 0x4600000b, 0x20160000, 0x301d1f08, 0x311d1600,
   0x200a1d00, 0x350b0004, 0x30091f10, 0x30171f18, 0x30181f20, 0x201f1f30,
   0x48000100]
def manualCode : List Nat :=
  [0x201f1fd0, 0x311f0100, 0x311f0c10, 0x341b0002, 0x311f1b18, 0x200a1f18,
   0x350b0004, 0x200c1f20, 0x350d0004, 0x46010009, 0x20160000, 0x301d1f10,
   0x311d1600, 0x200a1d00, 0x350b0004, 0x30011f00, 0x201f1f30, 0x48000100]
def implCode : List Nat :=
  [0x201f1f80, 0x311f0100, 0x311f0c10, 0x311f0818, 0x311f0920, 0x311f1728,
   0x311f1830, 0x201b0a00, 0x30181b00, 0x200a0000, 0x350b002e, 0x200c1f60,
   0x350d0004, 0x4601fc80, 0x62010021, 0x20170a00, 0x200a1700, 0x62010101,
   0x20090a00, 0x340a0016, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036,
   0x30150a08, 0x200a0900, 0x200b1500, 0x6201010c, 0x410a0002, 0x46000011,
   0x200a1800, 0x340b0006, 0x6201010a, 0x20160a00, 0x20180008, 0x23081601,
   0x40080004, 0x200b1800, 0x340a0003, 0x4600fc85, 0x20160000, 0x301d1f10,
   0x311d1600, 0x200a1d00, 0x350b0004, 0x46000039, 0x340a001c, 0x60000050,
   0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08, 0x200a1500, 0x340b0006,
   0x6201010a, 0x410a0002, 0x46000015, 0x341b0006, 0x311f1b38, 0x341b0027,
   0x311f1b40, 0x341b0027, 0x311f1b48, 0x341b0027, 0x311f1b50, 0x311f0958,
   0x200a1f38, 0x350b002f, 0x200c1f60, 0x350d0004, 0x4601ff55, 0x20160000,
   0x301d1f10, 0x311d1600, 0x200a1d00, 0x350b0004, 0x4600001a, 0x200a0000,
   0x350b002e, 0x200c1f60, 0x350d0023, 0x46010026, 0x30161f60, 0x30151f68,
   0x30141f70, 0x30131f78, 0x311f1638, 0x311f1540, 0x311f1448, 0x311f1350,
   0x311f0958, 0x200a1f38, 0x350b002f, 0x200c1f60, 0x350d0004, 0x4601ff3c,
   0x20160000, 0x301d1f10, 0x311d1600, 0x200a1d00, 0x350b0004, 0x46000001,
   0x30081f18, 0x30091f20, 0x30171f28, 0x30181f30, 0x30011f00, 0x351a0030,
   0x011f1f1a, 0x48000100]
def triggerCode : List Nat :=
  [0x201f1ff0, 0x311f0c08, 0x301d1f08, 0x341b0031, 0x311d1b00, 0x200a1d00,
   0x350b0004, 0x201f1f10, 0x48000100]
def nativeCode : List Nat :=
  [0x201f1fc0, 0x311f0100, 0x311f0c10, 0x311f1718, 0x311f1820, 0x340a0000,
   0x60000050, 0x200b0a00, 0x340a0001, 0x62010036, 0x30150a08, 0x200a1500,
   0x340b0002, 0x6201010b, 0x410a0002, 0x46000015, 0x200a0000, 0x350b002e,
   0x200c1f30, 0x350d0004, 0x4601f998, 0x30181f30, 0x340a0006, 0x340b0002,
   0x6201010a, 0x20170a00, 0x340a0031, 0x200b1700, 0x600000e0, 0x60000042,
   0x20160000, 0x301d1f10, 0x311d1600, 0x200a1d00, 0x350b0004, 0x46000027,
   0x341b0006, 0x311f1b28, 0x200a1f28, 0x350b0004, 0x200c1f30, 0x350d0004,
   0x4601f914, 0x340a0000, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036,
   0x30150a08, 0x200a1500, 0x340b0002, 0x6201010b, 0x410a0002, 0x4600000f,
   0x200a0000, 0x350b002e, 0x200c1f30, 0x350d0004, 0x4601f972, 0x30181f30,
   0x340a0006, 0x340b0002, 0x6201010a, 0x20170a00, 0x340a0031, 0x200b1700,
   0x600000e0, 0x60000042, 0x20160000, 0x301d1f10, 0x311d1600, 0x200a1d00,
   0x350b0004, 0x46000001, 0x30171f18, 0x30181f20, 0x30011f00, 0x201f1f40,
   0x48000100]

inductive Key where
  | status | deadline | count
  deriving DecidableEq, Repr

inductive Event where
  | read (key : Key)
  | height | clear | writeZero | writeWinner | disable
  deriving DecidableEq, Repr

inductive Cell where
  | raw (v : Nat) | ptr (p : Nat) | saved (r : Nat)
  | path (k : Key) | bytes (k : Key) | record (k : Key)
  | status (active : Bool) | deadline | count | block | now
  | schema | zero | one | qtyZero | error | publishedError | trigger | publishedTrigger
  | tick | volume | bids | asks | unused
  deriving DecidableEq, Repr

structure Input where
  active : Bool
  early : Bool
  empty : Bool
  success : Bool
  deriving Repr

structure Machine where
  regs : Nat → Cell
  memory : Nat → Cell
  events : List Event

def beginCall : Machine :=
  ⟨fun i => match i with
    | 31 => .ptr 512 | 1 => .raw 10000 | 12 => .ptr 640 | _ => .saved i,
    fun _ => .unused, []⟩

def get (s : Machine) (i : Nat) := if i = 0 then Cell.raw 0 else s.regs i
def put (s : Machine) (r : Nat) (v : Cell) : Machine :=
  {s with regs := fun j => if j = r then v else s.regs j}

def save (s : Machine) (p : Nat) (v : Cell) : Machine :=
  {s with memory := fun j => if j = p then v else s.memory j}

def record (s : Machine) (e : Event) := {s with events := s.events ++ [e]}

def literal : Nat → Option Cell
  | 0 => some (.path .status) | 1 => some .schema | 2 => some .one
  | 3 => some .error | 4 => some (.raw 1) | 6 => some .zero
  | 22 => some (.path .deadline) | 28 => some (.path .count)
  | 35 => some (.raw 4) | 39 => some .qtyZero | 46 => some (.raw 0)
  | 47 => some (.raw 5) | 48 => some (.raw 128) | 49 => some .trigger
  | _ => none

def host (h : Input) (s : Machine) (w : Nat) : Option Machine := do
  let flag := fun b : Bool => put s 10 (.raw b.toNat)
  match w, get s 10, get s 11 with
  | 0x60000050, .path k, _ => return record (put s 10 (.bytes k)) (.read k)
  | 0x62010036, .schema, .bytes k => return put s 10 (.record k)
  | 0x62010021, _, _ => return record (put s 10 .block) .height
  | 0x62010101, .block, _ => return put s 10 .now
  | 0x6201010c, .now, .deadline => return flag h.early
  | 0x6201010a, .status active, .one => return flag active
  | 0x6201010b, .status active, .one => return flag (!active)
  | 0x6201010a, .count, .zero => return flag h.empty
  | 0x6201010a, .zero, .zero => return flag true
  | 0x6201010a, .zero, .one | 0x6201010a, .one, .zero => return flag false
  | 0x600000e0, .error, _ => return put s 10 .publishedError
  | 0x600000e0, .trigger, _ => return put s 10 .publishedTrigger
  | 0x60000042, .publishedTrigger, .raw 0 => return record s .disable
  | _, _, _ => none

def step (h : Input) (s : Machine) (w : Nat) : Option Machine := do
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match w / 16777216 with
  | 0x01 =>
    let .ptr a := get s y | none
    let .raw b := get s z | none
    return put s x (.ptr (a+b))
  | 0x20 =>
    if z = 0 then return put s x (get s y)
    match get s y with
    | .ptr a => return put s x (.ptr (← AuctionSweep.address a z))
    | .raw 0 => if z < 128 then some (put s x (.raw z)) else none
    | _ => none
  | 0x23 =>
    let .raw n := get s y | none
    guard (z = 1 ∧ n < 2)
    return put s x (.raw (1-n))
  | 0x30 =>
    match get s y with
    | .ptr a => return put s x (s.memory (← AuctionSweep.address a z))
    | .record k =>
      guard (z = 8)
      let v := match k with
        | .status => Cell.status (h.active && !s.events.contains .writeZero && !s.events.contains .writeWinner)
        | .deadline => .deadline
        | .count => .count
      return put s x v
    | _ => none
  | 0x31 =>
    let .ptr a := get s x | none
    return save s (← AuctionSweep.address a z) (get s y)
  | 0x34 | 0x35 => return put s x (← literal (w%65536))
  | _ => host h s w

def fetch (pc : Nat) : Option Nat :=
  if pc ≥ 2614 then nativeCode[pc-2614]?
  else if pc ≥ 994 then triggerCode[pc-994]?
  else if pc ≥ 884 then implCode[pc-884]?
  else if pc ≥ 866 then manualCode[pc-866]?
  else if pc ≥ 32 then AuctionReads.abortWords[pc-32]?
  else if pc ≥ 1 then activeCode[pc-1]? else none

inductive Exit where
  | returned | rejected (code : Nat) | failedClear
  deriving DecidableEq, Repr
abbrev Trace := List Event × Exit

/-- Only read a result after a successful private call. The caller can
    depend on its preserved registers, including the saved block height. -/
def resume (s : Machine) (out count : Nat) : Machine :=
  {s with regs := fun r =>
    if r = 10 then .ptr out else if r = 11 then .raw count
    else if r ∈ [1,2,3,4,5,6,7,8,9,23,24,31] then s.regs r else .unused}

def clear (s : Machine) : Option (Nat × Machine) := do
  let .ptr sp := get s 31 | none
  let .raw ret := get s 1 | none
  guard (get s 10 = .raw 0 ∧ get s 11 = .raw 0 ∧ get s 12 = .ptr (sp+96) ∧ get s 13 = .raw 4)
  let t := save (save s (sp+96) .tick) (sp+104) .volume
  let u := save (save t (sp+112) .bids) (sp+120) .asks
  return (ret, resume (record u .clear) (sp+96) 4)

def write (s : Machine) : Option (Nat × Machine) := do
  let .ptr sp := get s 31 | none
  let .raw ret := get s 1 | none
  guard (get s 10 = .ptr (sp+56) ∧ get s 11 = .raw 5 ∧ get s 12 = .ptr (sp+96) ∧ get s 13 = .raw 1)
  let fields := [56,64,72,80,88].map fun offset => s.memory (sp+offset)
  let event ← match fields with
    | [.tick,.volume,.bids,.asks,.now] => some Event.writeWinner
    | [.zero,.qtyZero,.qtyZero,.qtyZero,.now] => some Event.writeZero
    | _ => none
  return (ret, resume (record (save s (sp+96) (.raw 0)) event) (sp+96) 1)

def execute (h : Input) : Nat → Nat → Machine → Option Trace
  | 0, _, _ => none
  | n+1, pc, s => do
    if pc = 10000 then
      guard (get s 31 = .ptr 512 ∧ get s 10 = .ptr 640 ∧ get s 11 = .raw 1 ∧ s.memory 640 = .raw 0)
      guard ([2,3,4,5,6,7,8,9,23,24].all fun r => get s r == .saved r)
      return (s.events, .returned)
    if pc = 1003 then
      let (ret,t) ← clear s
      if !h.success then return (t.events, .failedClear)
      execute h n ret t
    else if pc = 783 then
      let (ret,t) ← write s
      execute h n ret t
    else
      let w ← fetch pc
      let x := w / 65536 % 256
      let y := w / 256 % 256
      let op := w / 16777216
      if w = 0x60000004 then
        guard (get s 10 = .publishedError ∧ ([12,13,14,15].all fun j => get s j == .raw 0))
        let .raw code := get s 11 | none
        return (s.events, .rejected code)
      else if op = 0x46 then
        guard (x ≤ 1)
        let dest ← AuctionLoop.target pc w x
        if x = 1 ∧ dest ∈ [1,994] then guard (get s 10 = .raw 0 ∧ get s 11 = .raw 0 ∧ get s 13 = .raw 1)
        if x = 1 ∧ dest = 884 then guard (get s 11 = .raw 1 ∧ get s 13 = .raw 1)
        execute h n dest (if x = 1 then put s 1 (.raw (pc+1)) else s)
      else if op = 0x48 then
        guard (w = 0x48000100)
        let .raw dest := get s 1 | none
        execute h n dest s
      else if op = 0x40 ∨ op = 0x41 then
        let .raw a := get s x | none
        let .raw b := get s y | none
        guard (w%256 < 128)
        execute h n (if (op = 0x40 ↔ a = b) then pc+w%256 else pc+1) s
      else execute h n (pc+1) (← step h s w)

def trace (native : Bool) (h : Input) :=
  execute h 300 (if native then 2614 else 866) beginCall

def expected (native : Bool) (h : Input) : Trace :=
  let pre := if native then [Event.read .status] else []
  let during := pre ++ [.read .status, .height, .read .deadline]
  let done := if native then [Event.read .status, .disable] else []
  if !h.active then
    if native then ([.read .status,.disable],.returned) else ([.read .status],.rejected 7)
  else if h.early then
    if native then (during ++ [.read .status],.returned) else (during,.rejected 8)
  else if h.empty then (during ++ [.read .count,.writeZero] ++ done,.returned)
  else if h.success then (during ++ [.read .count,.clear,.writeWinner] ++ done,.returned)
  else (during ++ [.read .count,.clear],.failedClear)

theorem paths (native : Bool) (h : Input) :
    trace native h = some (expected native h) := by
  obtain ⟨a,b,c,d⟩ := h
  cases native <;> cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

open AuctionGrid (Image)
open AuctionSweep (Read)
open AuctionErrors.Projection (clearing)

def calculate (read : Read) (g : Grid) (base quote : Bool) : Option (Except Cause Epoch) := do
  match ← AuctionScales.scales g base quote with
  | .error f => return .error f
  | .ok scales =>
    guard (scales = ((g.baseScale.getD 28).val, (g.quoteScale.getD 28).val))
    AuctionGrid.run read g

def answer (i : Image) (g : Grid) (base quote : Bool) : Except Cause Epoch :=
  if base = false then .error .base
  else if quote = false then .error .quote
  else clearing i.table i.side i.key i.stop g

theorem calculated {read : Read} {i : Image} {g : Grid}
    (lower : 0 < g.lower) (space : 0 < g.spacing)
    (consistent : AuctionEntry.Extends i g read) (base quote : Bool) :
    calculate read g base quote = some (answer i g base quote) := by
  unfold calculate
  rw [AuctionScales.loaded, AuctionGrid.evaluated lower space (AuctionEntry.extends_iff.mp consistent)]
  cases base <;> cases quote <;> simp [answer,guard,bind,Option.bind]

def action (g : Grid) (now : Nat) (epoch : Except Cause Epoch) :
    Trace → Option (Except Cause Action)
  | (_, .rejected 7) => some (.error .inactive)
  | (_, .rejected 8) => some (.error .early)
  | (_, .rejected _) => none
  | (_, .failedClear) =>
    match epoch with
    | .ok _ => none
    | .error f => some (.error f)
  | (events, .returned) =>
    let disable := events.contains .disable
    if events.contains .writeZero then some (.ok ⟨some (blank g 0,now),disable⟩)
    else if events.contains .writeWinner then
      match epoch with
      | .error _ => none
      | .ok e => some (.ok ⟨some (e,now),disable⟩)
    else some (.ok ⟨none,disable⟩)

def successful : Except Cause Epoch → Bool
  | .ok _ => true
  | .error _ => false

def close (read : Read) (g : Grid) (active : Nat) (native : Bool)
    (status deadline now : Nat) (base quote : Bool) : Option (Except Cause Action) := do
  let on := decide (status = 1)
  let early := decide (now < deadline)
  let empty := decide (active = 0)
  let out ← if on && !early && !empty then calculate read g base quote
            else some (.ok (blank g 0))
  let seen ← trace native ⟨on,early,empty,successful out⟩
  action g now out seen

theorem writes (g : Grid) (native : Bool) (now : Nat) (out : Except Cause Epoch) :
    action g now out (expected native ⟨true,false,false,successful out⟩) =
      some (out.bind fun e => .ok ⟨some (e,now),native⟩) := by
  cases native <;> cases out <;> rfl

theorem linked {read : Read} {i : Image} {g : Grid}
    (lower : 0 < g.lower) (space : 0 < g.spacing)
    (consistent : AuctionEntry.Extends i g read) (active : Nat)
    (native : Bool) (status deadline now : Nat) (base quote : Bool) :
    close read g active native status deadline now base quote =
      some (invoke i.table i.side i.key i.stop active g native status deadline now base quote) := by
  unfold close
  simp only [calculated lower space consistent, paths, bind, Option.bind]
  by_cases off : status ≠ 1
  · cases native <;> simp [off,expected,action,invoke]
  by_cases before : now < deadline
  · cases native <;> simp [off,before,expected,action,invoke]
  by_cases empty : active = 0
  · cases native <;> simp [off,before,empty,expected,action,invoke]
  simp only [Decidable.not_not.mp off, decide_true, decide_eq_false before,
    decide_eq_false empty, Bool.not_false, Bool.and_true, ite_true, writes, invoke]
  cases base <;> cases quote <;> simp [answer, empty, before, Except.bind]


open AuctionClose (Pool History held pending liveCount)
open AuctionClose.Projection (legal compute)
open AuctionBook.Projection (Config Book slots)
open AuctionScan (Table Indexed)
open AuctionGrid (snapshot)
open AuctionSettlement (Slot)

def Executes (i : Image) (g : Grid) (active : Nat) (native : Bool)
    (status deadline now : Nat) (base quote : Bool) (out : Except Cause Action) :=
  ∃ read, AuctionEntry.Extends i g read ∧
    close read g active native status deadline now base quote = some out

variable {i : Image} {g : Grid} {active status deadline now : Nat} {native base quote : Bool}

theorem result (grid : legal g) (out : Except Cause Action) :
    Executes i g active native status deadline now base quote out ↔
      invoke i.table i.side i.key i.stop active g native status deadline now base quote = out := by
  constructor
  · rintro ⟨r,h,run⟩
    rw [linked grid.1 grid.2.2.1 h] at run
    exact Option.some.inj run
  · rintro rfl
    exact ⟨_,AuctionEntry.supplied i g,linked grid.1 grid.2.2.1 (AuctionEntry.supplied i g) ..⟩

theorem first_fault (grid : legal g) (f : Cause) :
    Executes i g active native status deadline now base quote (.error f) ↔
      AuctionErrors.Reason i.table i.stop active native status deadline now base quote f :=
  (result grid _).trans (AuctionErrors.invoke_error grid.2.1)

variable {n : Nat} {p : Pool n} {c : Config} {b : Book n} {t : Table}
  {before locked : Ledger.State n} {absent : Nat → Bool} {missing : AuctionCrossing.Missing}

theorem written (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b []) (due : c.deadline ≤ now) (out : Except Cause Action) :
    Executes (snapshot t c b absent missing) c.grid b.active native 1 c.deadline now true true out ↔
      out = .ok ⟨some (compute c.grid (slots b),now),native⟩ := by
  rw [result (AuctionBook.safe history).grid]
  exact (congrArg (· = out) (AuctionErrors.reachable (native := native) history indexed due)).to_iff.trans
    eq_comm

theorem reserves {e : Epoch} {k time : Nat} {disable : Bool} {final : Ledger.State n} {ys : List Slot}
    (history : AuctionBook.Reachable p c before b locked)
    (indexed : Indexed t c b [])
    (success : Executes (snapshot t c b absent missing) c.grid b.active native 1 c.deadline now
      true true (.ok ⟨some (e,time),disable⟩))
    (payments : History p e locked (slots b) final ys k) :
    held p e (before.balance p.base p.vault) (before.balance p.quote p.vault) final (pending e [] ys) ∧
    liveCount ys + k = b.active ∧ ys.length ≤ 64 := by
  have h := (result (AuctionBook.safe history).grid _).mp success
  apply AuctionTotals.reserves (native := native) (now := now) (time := time)
    (disable := disable) history indexed _ payments
  rw [← AuctionErrors.ordinary]
  exact congrArg Except.toOption h

end SoraSwap.AuctionDispatch
