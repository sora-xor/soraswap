/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AuctionErrors

/-!
Baseline IVM words in EpochAuction.totals_at_tick. Entry is the tag load
of the first-index option. A caller supplies the row body between the
index guard and either the side dispatch or the skip edge. See AUCTION_LOOP.md.
-/
namespace SoraSwap.AuctionLoop

open AuctionSettlement (Epoch)
open AuctionScan (Table)
open AuctionErrors.Projection (Cause Side visit rows totals)
open AuctionTotals.Projection (Pair Totals)

def callSweep : List Nat :=
  [0x4601125b]
def callMid : List Nat :=
  [0x46011171]
def present : List Nat :=
  [0x30160800, 0x40160002, 0x46000007]
def missing : List Nat :=
  [0x2007001c, 0x20050001, 0x40050004, 0x200b0700, 0x340a0003, 0x4600e8f3]
def initial : List Nat :=
  [0x30070808, 0x341d0027, 0x311f1d18, 0x341d0027, 0x311f1d20, 0x341d0006,
   0x311f1d28]
def limitTest : List Nat :=
  [0x340b0039, 0x300a1f28, 0x6201010c, 0x410a0002, 0x46000131]
def addIndex : List Nat :=
  [0x200a0700, 0x300b1f28, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010105,
   0x20030a00]
def readStop : List Nat :=
  [0x340a0040, 0x60000050, 0x200b0a00, 0x340a0001, 0x62010036,
   0x30150a08]
def breakAt : List Nat :=
  [0x200a0300, 0x200b1500, 0x6201010f, 0x400a0002, 0x4600011f]
def sideTest : List Nat :=
  [0x200a0500, 0x340b0002, 0x6201010a, 0x410a0002, 0x46000070]
def bid : List Nat :=
  [0x200b0300, 0x300a1f20, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010143,
   0x20140a00, 0x301b1f18, 0x200e1b00, 0x200d1400]
def savePair : List Nat :=
  [0x201d0e00, 0x311f1d30, 0x201d0d00, 0x311f1d38]
def addOne : List Nat :=
  [0x340b0002, 0x300a1f28, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010105,
   0x20140a00]
def rotate : List Nat :=
  [0x301b1f30, 0x201d1b00, 0x311f1d18, 0x301b1f38, 0x201d1b00,
   0x311f1d20, 0x201d1400, 0x311f1d28, 0x4600ff2e]
def ask : List Nat :=
  [0x200b0300, 0x300a1f18, 0x200c0000, 0x200d0000, 0x200e0000, 0x62010143,
   0x200e0a00, 0x301b1f20, 0x200d1b00, 0x4600ff92]
def skip : List Nat :=
  [0x301b1f18, 0x201d1b00, 0x311f1d30, 0x301b1f20, 0x201d1b00, 0x311f1d38,
   0x4600ff8f]
def least : List Nat :=
  [0x300a1f20, 0x300b1f18, 0x6201014d, 0x410a0002, 0x4600001f]
def useBid : List Nat :=
  [0x301b1f20, 0x20161b00]
def publish : List Nat :=
  [0x301d1f10, 0x301b1f20, 0x311d1b00, 0x301b1f18, 0x311d1b08, 0x311d1610,
   0x200a1d00, 0x350b0011]
def useAsk : List Nat :=
  [0x301b1f18, 0x20161b00, 0x4600ffe2]

inductive Cell where
  | raw (n : Nat)
  | int (n : Nat)
  | qty (n : Nat)
  | stack | result | descriptor | path | schema
  | encoded (n : Nat)
  | decoded (n : Nat)
  | first (n : Option Nat)
  | unused
  deriving DecidableEq, Repr

structure State where
  regs : Nat → Cell
  frame : Nat → Cell
  output : Nat → Cell

def get (s : State) (i : Nat) := if i = 0 then Cell.raw 0 else s.regs i

def set (s : State) (i : Nat) (x : Cell) : State :=
  {s with regs := fun r => if r = i then x else s.regs r}

def ptr : Nat → Option Cell
  | 1 => some .schema
  | 2 => some (.int 1)
  | 3 => some .descriptor
  | 6 => some (.int 0)
  | 39 => some (.qty 0)
  | 57 => some (.int 64)
  | 64 => some .path
  | _ => none

def load (s : State) (src off : Nat) : Option Cell :=
  match get s src with
  | .stack => some (s.frame off)
  | .decoded x => if off = 8 then some (.int x) else none
  | .first n =>
    if off = 0 then some (.raw n.isSome.toNat)
    else if off = 8 then n.map Cell.int else none
  | _ => none

def store (s : State) (dst src off : Nat) : Option State :=
  match get s dst with
  | .stack => some {s with frame := fun i => if i = off then get s src else s.frame i}
  | .result => if off ≤ 16 then
      some {s with output := fun i => if i = off then get s src else s.output i}
    else none
  | _ => none

-- The handles denote canonical values in the corresponding units.
-- These syscall summaries assume successful decoding and exact arithmetic.
def host (stop : Nat) (s : State) (w : Nat) : Option State :=
  match w, get s 10, get s 11 with
  | 0x60000050, .path, _ => some (set s 10 (.encoded stop))
  | 0x62010036, .schema, .encoded v => some (set s 10 (.decoded v))
  | 0x6201010c, .int x, .int y => some (set s 10 (.raw (if x < y then 1 else 0)))
  | 0x6201010f, .int x, .int y => some (set s 10 (.raw (if x ≥ y then 1 else 0)))
  | 0x6201010a, .int x, .int y => some (set s 10 (.raw (if x = y then 1 else 0)))
  | 0x6201014d, .qty x, .qty y => some (set s 10 (.raw (if x ≤ y then 1 else 0)))
  | 0x62010105, .int x, .int y =>
    if get s 12 = .raw 0 ∧ get s 13 = .raw 0 ∧ get s 14 = .raw 0 then
      some (set s 10 (.int (x + y)))
    else none
  | 0x62010143, .qty x, .qty y =>
    if get s 12 = .raw 0 ∧ get s 13 = .raw 0 ∧ get s 14 = .raw 0 then
      some (set s 10 (.qty (x + y)))
    else none
  | _, _, _ => none

def step (stop : Nat) (s : State) (w : Nat) : Option State :=
  let x := w / 65536 % 256
  let y := w / 256 % 256
  let z := w % 256
  match w / 16777216 with
  | 0x20 => if z = 0 then some (set s x (get s y))
    else if y = 0 ∧ z < 128 then some (set s x (.raw z)) else none
  | 0x30 => if z < 128 ∧ z % 8 = 0 then (load s y z).map (set s x) else none
  | 0x31 => if z < 128 ∧ z % 8 = 0 then store s x y z else none
  | 0x34 => (ptr (w % 65536)).map (set s x)
  | 0x35 => if w % 65536 = 17 then some (set s x (.raw 3)) else none
  | _ => host stop s w

-- Relative word addresses are based at the current instruction.
def target (pc w link : Nat) : Option Nat :=
  let d := w % 65536
  if w / 65536 ≠ 0x4600 + link then none
  else if d < 32768 then some (pc + d)
  else if pc + d ≥ 65536 then some (pc + d - 65536) else none

theorem callers : callSweep.map (fun w => target 1152 w 1) = [some 5851] ∧
    callMid.map (fun w => target 1386 w 1) = [some 5851] := by decide

-- A taken branch or jump ends the current block and supplies its successor.
def run (stop : Nat) (pc : Nat) (s : State) : List Nat → Option (Nat × State)
  | [] => some (pc,s)
  | w :: ws =>
    let op := w / 16777216
    if op = 0x46 then (target pc w 0).map fun dest => (dest,s)
    else if op = 0x40 ∨ op = 0x41 then
      let d := w % 256
      match get s (w / 65536 % 256), get s (w / 256 % 256) with
      | .raw x, .raw y =>
        if d ≥ 128 then none
        else if (op = 0x40 ↔ x = y) then some (pc+d,s)
        else run stop (pc+1) s ws
      | _, _ => none
    else (step stop s w).bind (fun t => run stop (pc+1) t ws)

def Context (s : State) (e : Epoch) :=
  s.regs 31 = .stack ∧ s.frame 16 = .result ∧
  s.regs 24 = .int e.tick ∧ s.regs 23 = .int (e.baseScale.getD 28).val ∧
  s.regs 9 = .qty (AuctionSettlement.Projection.lot e)

def Ready (s : State) (e : Epoch) (first i : Nat) (a : Pair) :=
  Context s e ∧ s.regs 7 = .int first ∧ s.frame 40 = .int i ∧
  s.frame 32 = .qty a.1 ∧ s.frame 24 = .qty a.2

variable {s : State} {first i stop : Nat} {e : Epoch} {a : Pair}

private theorem start (context : Context s e) (opt : s.regs 8 = .first (some first)) :
    ∃ t, run stop 5925 s present = some (5934,t) ∧
      ∃ u, run stop 5934 t initial = some (5941,u) ∧ Ready u e first 0 (0,0) := by
  obtain ⟨sp,out,tick,scale,lot⟩ := context
  simp [run,present,initial,step,load,get,store,set,ptr,target,Ready,Context,
    opt,sp,out,tick,scale,lot]

private theorem absent (opt : s.regs 8 = .first none) :
    ∃ t, run stop 5925 s present = some (5928,t) ∧
      ∃ u, run stop 5928 t missing = some (32,u) ∧ u.regs 10 = .descriptor ∧
        u.regs 11 = .raw (AuctionErrors.Projection.code .OrderIndexCorrupt) := by
  simp [run,present,missing,step,load,get,set,ptr,target,opt,AuctionErrors.Projection.code]

theorem limit (ready : Ready s e first i a) :
    ∃ t, run stop 5941 s limitTest = some (if i < 64 then 5946 else 6250,t) ∧
      Ready t e first i a := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  by_cases live : i < 64 <;>
    simp [run,limitTest,step,host,load,get,set,ptr,target,Ready,Context,
      sp,out,tick,scale,lot,idx,pos,b,q,live]

private theorem added (ready : Ready s e first i a) :
    ∃ t, run stop 5946 s addIndex = some (5953,t) ∧
      Ready t e first i a ∧ t.regs 3 = .int (first+i) := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,addIndex,step,host,load,get,set,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q]

private theorem bound (ready : Ready s e first i a) (num : s.regs 3 = .int (first+i)) :
    ∃ t, run stop 5953 s readStop = some (5959,t) ∧
      Ready t e first i a ∧ t.regs 3 = .int (first+i) ∧ t.regs 21 = .int stop := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,readStop,step,host,load,get,set,ptr,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q,num]

private theorem branch (ready : Ready s e first i a) (num : s.regs 3 = .int (first+i))
    (endAt : s.regs 21 = .int stop) :
    ∃ t, run stop 5959 s breakAt = some (if first+i < stop then 5964 else 6250,t) ∧
      Ready t e first i a ∧ t.regs 3 = .int (first+i) := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  by_cases live : first+i < stop
  · simp [run,breakAt,step,host,get,set,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q,num,endAt,
      live,Nat.not_le.mpr live]
  · simp [run,breakAt,step,host,get,set,target,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q,num,
      endAt,live,Nat.le_of_not_gt live]

def indexTest (stop : Nat) (s : State) : Option (Nat × State) := do
  let (5953,x) ← run stop 5946 s addIndex | none
  let (5959,y) ← run stop 5953 x readStop | none
  run stop 5959 y breakAt

theorem index (ready : Ready s e first i a) :
    ∃ t, indexTest stop s = some (if first+i < stop then 5964 else 6250,t) ∧
      Ready t e first i a ∧ t.regs 3 = .int (first+i) := by
  obtain ⟨x,hx,hx',xval⟩ := added (stop := stop) ready
  obtain ⟨y,hy,hy',yval,lim⟩ := bound (stop := stop) hx' xval
  obtain ⟨z,hz,ok⟩ := branch hy' yval lim
  exact ⟨z,by simp [indexTest,hx,hy,hz],ok⟩

def probe (stop : Nat) (s : State) : Option (Nat × State) := do
  let (pc,t) ← run stop 5941 s limitTest
  if pc = 5946 then indexTest stop t else some (pc,t)

theorem guard (ready : Ready s e first i a) :
    ∃ t, probe stop s = some (if i < 64 ∧ first+i < stop then 5964 else 6250,t) ∧
      Ready t e first i a ∧ (i < 64 → t.regs 3 = .int (first+i)) := by
  obtain ⟨t,ht,h⟩ := limit (stop := stop) ready
  by_cases live : i < 64
  · obtain ⟨u,hu,r,num⟩ := index (stop := stop) h
    exact ⟨u,by simp [probe,ht,live,hu],r,fun _ => num⟩
  · exact ⟨t,by simp [probe,ht,live],h,by simp [live]⟩

-- The intervening code may skip the row or hand the capacity and
-- side to the two accumulator arms. No post-addition memory is assumed.
inductive Supply (s : State) (a : Pair) : Nat → Pair → Prop
  | skip : Supply s a 6243 a
  | bid {v} : s.regs 5 = .int 1 → s.regs 3 = .qty v → Supply s a 6117 (a.1+v,a.2)
  | ask {v} : s.regs 5 = .int 2 → s.regs 3 = .qty v → Supply s a 6117 (a.1,a.2+v)

def Staged (s : State) (e : Epoch) (first i : Nat) (v : Pair) :=
  Context s e ∧ s.regs 7 = .int first ∧ s.frame 40 = .int i ∧
  s.frame 56 = .qty v.1 ∧ s.frame 48 = .qty v.2

private theorem skipped (ready : Ready s e first i a) :
    ∃ t, run stop 6243 s skip = some (6136,t) ∧ Staged t e first i a := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,skip,step,load,get,set,store,target,Staged,Context,sp,out,tick,scale,lot,idx,pos,b,q]

private theorem dispatch {k : Nat} (ready : Ready s e first i a) (side : s.regs 5 = .int k) :
    ∃ t, run stop 6117 s sideTest = some (if k = 1 then 6122 else 6233,t) ∧
      Ready t e first i a ∧ t.regs 3 = s.regs 3 := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  by_cases h : k = 1 <;>
    simp [run,sideTest,step,host,get,set,ptr,target,Ready,Context,sp,out,tick,scale,lot,idx,
      pos,b,q,side,h]

def Updated (s : State) (e : Epoch) (first i : Nat) (v : Pair) :=
  Context s e ∧ s.regs 7 = .int first ∧ s.frame 40 = .int i ∧
  s.regs 13 = .qty v.1 ∧ s.regs 14 = .qty v.2

private theorem addBid {v : Nat} (ready : Ready s e first i a) (value : s.regs 3 = .qty v) :
    ∃ t, run stop 6122 s bid = some (6132,t) ∧ Updated t e first i (a.1+v,a.2) := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,bid,step,host,get,load,set,Updated,Context,sp,out,tick,scale,lot,idx,pos,b,q,value]

private theorem addAsk {v : Nat} (ready : Ready s e first i a) (value : s.regs 3 = .qty v) :
    ∃ t, run stop 6233 s ask = some (6132,t) ∧ Updated t e first i (a.1,a.2+v) := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,ask,step,host,get,load,set,target,Updated,Context,sp,out,tick,scale,lot,idx,pos,b,q,value]

private theorem saved (pending : Updated s e first i a) :
    ∃ t, run stop 6132 s savePair = some (6136,t) ∧ Staged t e first i a := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := pending
  simp [run,savePair,step,get,store,set,Staged,Context,sp,out,tick,scale,lot,idx,pos,b,q]


def storePair (stop pc : Nat) (s : State) : Option (Nat × State) := do
  if pc = 6243 then run stop pc s skip
  else if pc = 6117 then
    let (dest,t) ← run stop pc s sideTest
    let (6132,u) ← if dest = 6122 then run stop dest t bid
      else if dest = 6233 then run stop dest t ask else none | none
    run stop 6132 u savePair
  else none

theorem staged {pc : Nat} {v : Pair} (ready : Ready s e first i a) (supply : Supply s a pc v) :
    ∃ t, storePair stop pc s = some (6136,t) ∧ Staged t e first i v := by
  cases supply with
  | skip => exact skipped ready
  | bid side amount =>
    obtain ⟨t,ht,r,eq⟩ := dispatch (stop := stop) ready side
    obtain ⟨u,hu,r'⟩ := addBid (stop := stop) r (eq.trans amount)
    obtain ⟨z,hz,h⟩ := saved (stop := stop) r'
    exact ⟨z,by simp [storePair,ht,hu,hz],h⟩
  | ask side amount =>
    obtain ⟨t,ht,r,eq⟩ := dispatch (stop := stop) ready side
    obtain ⟨u,hu,r'⟩ := addAsk (stop := stop) r (eq.trans amount)
    obtain ⟨z,hz,h⟩ := saved (stop := stop) r'
    exact ⟨z,by simp [storePair,ht,hu,hz],h⟩

private theorem increment (pending : Staged s e first i a) :
    ∃ t, run stop 6136 s addOne = some (6143,t) ∧ Staged t e first i a ∧
      t.regs 20 = .int (i+1) := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := pending
  simp [run,addOne,step,load,host,ptr,get,set,Staged,Context,sp,out,tick,scale,lot,idx,pos,b,q]

private theorem rotated (pending : Staged s e first i a) (k : s.regs 20 = .int (i+1)) :
    ∃ t, run stop 6143 s rotate = some (5941,t) ∧ Ready t e first (i+1) a := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,_,b,q⟩ := pending
  simp [run,rotate,step,load,get,store,set,target,Ready,Context,sp,out,tick,scale,lot,idx,b,q,k]

def advance (stop pc : Nat) (s : State) : Option State := do
  let (6136,t) ← storePair stop pc s | none
  let (6143,u) ← run stop 6136 t addOne | none
  let (5941,z) ← run stop 6143 u rotate | none
  return z

theorem advanced {pc : Nat} {v : Pair} (ready : Ready s e first i a)
    (supply : Supply s a pc v) :
    ∃ t, advance stop pc s = some t ∧ Ready t e first (i+1) v := by
  obtain ⟨t,ht,r⟩ := staged (stop := stop) ready supply
  obtain ⟨u,hu,r',k⟩ := increment (stop := stop) r
  obtain ⟨z,hz,h⟩ := rotated (stop := stop) r' k
  exact ⟨z,by simp [advance,ht,hu,hz],h⟩

private theorem smaller (ready : Ready s e first i a) :
    ∃ t, run stop 6250 s least = some (if a.1 ≤ a.2 then 6255 else 6285,t) ∧
      Ready t e first i a := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  by_cases cmp : a.1 ≤ a.2 <;>
    simp [run,least,step,load,host,get,set,target,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q,cmp]

def choose (stop : Nat) (s : State) : Option State := do
  let (pc,t) ← run stop 6250 s least
  let (6257,z) ← if pc = 6255 then run stop pc t useBid
    else if pc = 6285 then run stop pc t useAsk else none | none
  return z

private theorem left (ready : Ready s e first i a) :
    ∃ t, run stop 6255 s useBid = some (6257,t) ∧ Ready t e first i a ∧ t.regs 22 = .qty a.1 := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,useBid,step,load,get,set,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q]

private theorem right (ready : Ready s e first i a) :
    ∃ t, run stop 6285 s useAsk = some (6257,t) ∧ Ready t e first i a ∧ t.regs 22 = .qty a.2 := by
  obtain ⟨⟨sp,out,tick,scale,lot⟩,idx,pos,b,q⟩ := ready
  simp [run,useAsk,step,load,get,set,target,Ready,Context,sp,out,tick,scale,lot,idx,pos,b,q]

private theorem chosen (ready : Ready s e first i a) :
    ∃ t, choose stop s = some t ∧ Ready t e first i a ∧ t.regs 22 = .qty (min a.1 a.2) := by
  obtain ⟨t,ht,h⟩ := smaller (stop := stop) ready
  by_cases cmp : a.1 ≤ a.2
  · obtain ⟨u,hu,r,m⟩ := left (stop := stop) h
    exact ⟨u,by simp [choose,ht,cmp,hu],r,by rw [m,Nat.min_eq_left cmp]⟩
  · obtain ⟨u,hu,r,m⟩ := right (stop := stop) h
    exact ⟨u,by simp [choose,ht,cmp,hu],r,by rw [m,Nat.min_eq_right (Nat.le_of_not_ge cmp)]⟩

def result (stop : Nat) (s : State) : Option Totals := do
  let t ← choose stop s
  let (6265,u) ← run stop 6257 t publish | none
  let .result := u.regs 10 | none
  let .raw 3 := u.regs 11 | none
  let .qty x := u.output 0 | none
  let .qty y := u.output 8 | none
  let .qty z := u.output 16 | none
  return ⟨x,y,z⟩

def tuple (a : Pair) : Totals := ⟨a.1,a.2,min a.1 a.2⟩

theorem published (ready : Ready s e first i a) : result stop s = some (tuple a) := by
  obtain ⟨t,h,⟨⟨sp,out,_,_,_⟩,_,_,b,q⟩,m⟩ := chosen (stop := stop) ready
  simp [result,h,run,publish,step,store,load,get,set,sp,out,b,q,m,tuple]

abbrev Body := State → Option (Except Cause (Nat × State))

/-- Boundary at word 5964. The caller proves the lookup and capacity code
    faults exactly as visit, or leaves admissible inputs to the accumulation
    block. This requires preservation of the pre-addition bid and ask totals,
    first index, loop offset, frame/result pointers, price, scale and lot. -/
def Refines (body : Body) (t : Table) (side : Side) (key stop : Nat) (e : Epoch) (first : Nat) :=
  ∀ i a s, i < 64 → first+i < stop → Ready s e first i a → s.regs 3 = .int (first+i) →
    match visit t side key e (first+i) a with
    | .error f => body s = some (.error f)
    | .ok v => ∃ pc u, body s = some (.ok (pc,u)) ∧ Ready u e first i a ∧ Supply u a pc v

-- Fuel bounds just the calls of the body. At zero the emitted instructions
-- must still lead to the result table. Unsupported execution returns none.
def loop (stop : Nat) (body : Body) (s : State) (fuel : Nat) :
    Option (Except Cause Totals) := do
  let (pc,t) ← probe stop s
  if pc = 6250 then return .ok (← result stop t)
  if pc ≠ 5964 then none else
    match fuel with
    | 0 => none
    | n+1 =>
      match ← body t with
      | .error f => return .error f
      | .ok (dest,u) =>
        let next ← advance stop dest u
        loop stop body next n

def packet (x : Except Cause Pair) : Except Cause Totals := x.bind (fun a => .ok (tuple a))

variable {body : Body} {t : Table} {side : Side} {key fuel : Nat}

theorem run_rows (matchesBody : Refines body t side key stop e first)
    (ready : Ready s e first i a) (budget : i+fuel = 64) :
    loop stop body s fuel = some (packet (rows t side key stop e fuel (first+i) a)) := by
  induction fuel generalizing s i a with
  | zero =>
    obtain ⟨u,hu,r,_⟩ := guard (stop := stop) ready
    have full : ¬i < 64 := by omega
    rw [loop, rows]
    simp [hu,full,published (stop := stop) r,packet,Except.bind]
  | succ n ih =>
    obtain ⟨u,hu,r,indexed⟩ := guard (stop := stop) ready
    have live : i < 64 := by omega
    rw [loop, rows]
    by_cases past : first+i ≥ stop
    · simp [hu,past,Nat.not_lt.mpr past,published (stop := stop) r,packet,Except.bind]
    have more := Nat.lt_of_not_ge past
    have action := matchesBody i a u live more r (indexed live)
    simp only [hu,live,more,and_self,ite_true,bind,Option.bind,ne_eq,past,ite_false,
      not_true_eq_false]
    cases hv : visit t side key e (first+i) a with
    | error f =>
      rw [hv] at action
      change body u = some (.error f) at action
      simp [action,packet,Except.bind]
    | ok v =>
      rw [hv] at action
      obtain ⟨pc,z,hz,r',feed⟩ := action
      obtain ⟨next,hnext,ok⟩ := advanced (stop := stop) r' feed
      simp [hz,hnext,ih ok (by omega),Except.bind,Nat.add_assoc]

def execute (stop : Nat) (body : Body) (s : State) : Option (Except Cause Totals) := do
  let (pc,x) ← run stop 5925 s present
  if pc = 5928 then
    let (32,u) ← run stop pc x missing | none
    if u.regs 10 = .descriptor ∧
       u.regs 11 = .raw (AuctionErrors.Projection.code .OrderIndexCorrupt)
    then return .error .first else none
  else if pc = 5934 then
    let (5941,u) ← run stop pc x initial | none
    loop stop body u 64
  else none

def Faithful (body : Body) (t : Table) (side : Side) (key stop : Nat) (e : Epoch) :=
  ∀ first, t.first = some first → Refines body t side key stop e first

theorem linked (ctx : Context s e) (opt : s.regs 8 = .first t.first)
    (faithful : Faithful body t side key stop e) :
    execute stop body s = some (totals t side key stop e) := by
  cases startAt : t.first with
  | none =>
    rw [startAt] at opt
    obtain ⟨x,hx,u,hu,label,code⟩ := absent (stop := stop) opt
    rw [execute,hx,totals,startAt]
    change (do
      let (32,z) ← run stop 5928 x missing | none
      if z.regs 10 = .descriptor ∧
         z.regs 11 = .raw (AuctionErrors.Projection.code .OrderIndexCorrupt)
      then return (Except.error Cause.first : Except Cause Totals) else none) = some (.error .first)
    rw [hu]
    simp [label,code]
  | some n =>
    rw [startAt] at opt
    obtain ⟨x,hx,u,hu,r⟩ := start (stop := stop) ctx opt
    have sim := run_rows (fuel := 64) (faithful n startAt) r rfl
    rw [execute,hx,totals,startAt]
    change (do
      let (5941,z) ← run stop 5934 x initial | none
      loop stop body z 64) = _
    rw [hu]
    exact sim

theorem first_fault (ctx : Context s e) (opt : s.regs 8 = .first t.first)
    (faithful : Faithful body t side key stop e) (f : Cause) :
    execute stop body s = some (.error f) ↔ AuctionErrors.Fault t stop f := by
  rw [linked ctx opt faithful,Option.some.injEq,AuctionErrors.totals_error]

end SoraSwap.AuctionLoop
