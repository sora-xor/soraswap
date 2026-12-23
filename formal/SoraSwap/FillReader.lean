/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillBranches
import SoraSwap.CodeC10Word

/-!
C10 IVM instruction slice from the local DLMM swap_direction loop.
Registers hold raw words or stable handles interpreted as FillHeap.Word.
The read fragment is straight-line after the index check. No statement
about calls between that fragment and the counter update is assumed here.
-/
namespace SoraSwap.FillReader

open FillHeap (Word Heap Represents Allocated addr fields)
open SwapExecution (Write)

-- Start at the count load. The caller has already supplied r6.
def setup : List Nat := [0x30298000, 0x20b00000, 0x20200001, 0x201d8000]
def guardWords : List Nat := [0x43194040]
def loadWords : List Nat :=
  [0x20b00020, 0x10a8ec00, 0x01b1aa00,
   0x20a80010, 0x01a5aa00, 0x303d0000,
   0x20a80018, 0x01a5aa00, 0x30450000,
   0x20a80020, 0x01a5aa00, 0x30bd0000,
   0x20a80028, 0x01a5aa00, 0x30c50000]
def advance : List Nat := [0x01b0c800, 0x201d8000]
def back : Nat := 0x4607ffc1

inductive Op where
  | addi (dst a n : Nat)
  | add (dst a b : Nat)
  | mul (dst a b : Nat)
  | load (dst a : Nat)
  | bge (a b : Nat) (delta : Int)
  | jump (delta : Int)
  deriving DecidableEq, Repr

/-- Project only the C10 instructions used here. Require canonical
    encodings, nonnegative ADDI, zero-offset LOAD64 and discarded JAL link. -/
def project : CodeC10Word.Inst → Option Op
  | .three 0x01 d a b => some (.add d a b)
  | .three 0x10 d a b => some (.mul d a b)
  | .immediate 0x20 d a n => if n < 0 then none else some (.addi d a n.toNat)
  | .immediate 0x30 d a 0 => some (.load d a)
  | .branch 0x43 x y k => some (.bge x y k)
  | .jal 0 k => some (.jump k)
  | _ => none

def decode (w : Nat) : Option Op := (CodeC10Word.decode w).bind project

def readCode : List Op :=
  [.addi 22 0 32,.mul 21 3 22,.add 22 6 21,
   .addi 21 0 16,.add 20 22 21,.load 7 20,
   .addi 21 0 24,.add 20 22 21,.load 8 20,
   .addi 21 0 32,.add 20 22 21,.load 23 20,
   .addi 21 0 40,.add 20 22 21,.load 24 20]

theorem decoded :
    setup.mapM decode = some [.load 5 6,.addi 22 0 0,.addi 4 0 1,.addi 3 22 0] ∧
    guardWords.mapM decode = some [.bge 3 5 64] ∧
    loadWords.mapM decode = some readCode ∧
    advance.mapM decode = some [.add 22 3 4,.addi 3 22 0] ∧
    decode back = some (.jump (-63)) := by
  decide +kernel

abbrev Reg := Nat → Word

def put (r : Reg) (dst : Nat) (w : Word) : Reg :=
  fun i => if i = dst then w else r i

/-- Every arithmetic operand used by this slice is raw. A non-raw
    operand poisons the destination. Actual register zero reads as zero. -/
def get (r : Reg) (i : Nat) := if i = 0 then Word.raw 0 else r i

def binary (f : Nat → Nat → Nat) (x y : Word) : Word :=
  match x,y with
  | .raw a,.raw b => .raw (f a b % 2^64)
  | _,_ => .unused

structure State where
  regs : Reg
  reads : List Nat

def step (h : Heap) (s : State) : Op → Option State
  | .addi d a n => some {s with regs := put s.regs d (binary (· + ·) (get s.regs a) (.raw n))}
  | .add d a b => some {s with regs := put s.regs d (binary (· + ·) (get s.regs a) (get s.regs b))}
  | .mul d a b => some {s with regs := put s.regs d (binary (· * ·) (get s.regs a) (get s.regs b))}
  | .load d a =>
    match get s.regs a with
    | .raw p => some ⟨put s.regs d (h p),s.reads ++ [p]⟩
    | _ => none
  | _ => none

def run (h : Heap) (r : Reg) (ops : List Op) : Option State :=
  ops.foldlM (step h) ⟨r,[]⟩

def parse (r : Reg) : Option Write := do
  let .integer k := r 7 | none
  let .quantity x := r 8 | none
  let .quantity y := r 23 | none
  let .quantity f := r 24 | none
  return ⟨k,x,y,f⟩

def reads (base i : Nat) := [addr base i 0,addr base i 1,addr base i 2,addr base i 3]

variable {r : Reg} {b i n : Nat} {m : Heap} {ws : List Write}

theorem initialized (ptr : r 6 = .raw b) (count : m b = .raw n) :
    ∃ t, (setup.mapM decode).bind (run m r) = some t ∧ t.reads = [b] ∧
      t.regs 3 = .raw 0 ∧ t.regs 4 = .raw 1 ∧ t.regs 5 = .raw n ∧ t.regs 6 = .raw b := by
  rw [decoded.1]
  simp [run,List.foldlM,step,put,get,binary,ptr,count]

def loaded (m : Heap) (r : Reg) : Option (List Nat × Write) := do
  let s ← (loadWords.mapM decode).bind (run m r)
  (parse s.regs).map (fun w => (s.reads,w))

set_option maxRecDepth 4096 in
theorem fetch (region : Allocated b) (ptr : r 6 = .raw b)
    (idx : r 3 = .raw i) (live : i < 64) :
    loaded m r = (fields b m i).map (fun w => (reads b i,w)) := by
  have fit : b + i*32 + 40 < 2^64 := by
    simp only [Allocated,FillHeap.bytes] at region
    omega
  have mul : i*32 % 2^64 = i*32 := Nat.mod_eq_of_lt (by omega)
  have head : (b + i*32) % 2^64 = b + i*32 := Nat.mod_eq_of_lt (by omega)
  have off (k : Nat) (small : k ≤ 40) :
      (b + i*32 + k) % 2^64 = b + i*32 + k := Nat.mod_eq_of_lt (by omega)
  unfold loaded
  rw [decoded.2.2.1]
  simp [run,readCode,List.foldlM,step,put,get,binary,ptr,idx,mul,head,
    off 16 (by decide),off 24 (by decide),off 32 (by decide),off 40 (by decide),
    fields,reads,addr,parse]
  rfl

def signed (x : Nat) : Int :=
  if x < 2^63 then Int.ofNat x else Int.ofNat x - 2^64

/-- Instruction indices, with displacements counted from the current word. -/
def branch (r : Reg) : Option Int := do
  let [.bge x y d] ← guardWords.mapM decode | none
  let .raw index := get r x | none
  let .raw size := get r y | none
  if signed index ≥ signed size then some (6808 + d) else some 6809

structure Ready (r : Reg) (b i n : Nat) : Prop where
  index : r 3 = .raw i
  one : r 4 = .raw 1
  length : r 5 = .raw n
  ptr : r 6 = .raw b

theorem exits (ok : Ready r b i n) (within : i ≤ n) (small : n ≤ 64) :
    branch r = some (if i < n then 6809 else 6872) := by
  unfold branch
  rw [decoded.2.1]
  simp [get,signed,ok.index,ok.length,show i < 2^63 by omega,show n < 2^63 by omega]
  split <;> split <;> first | rfl | omega

def bump (m : Heap) (r : Reg) : Option Reg := do
  let t ← (advance.mapM decode).bind (run m r)
  let .jump delta ← decode back | none
  if 6871 + delta = 6808 then some t.regs else none

theorem next (ok : Ready r b i n) (live : i < 64) (h : Heap) :
    ∃ t, bump h r = some t ∧ Ready t b (i+1) n := by
  unfold bump
  rw [decoded.2.2.2.1,decoded.2.2.2.2]
  have size : (i + 1) % 2^64 = i + 1 := Nat.mod_eq_of_lt (by omega)
  simp [run,List.foldlM,step,put,get,binary,ok.index,ok.one,size]
  exact ⟨by simp [put],by simpa [put] using ok.one,by simpa [put] using ok.length,
         by simpa [put] using ok.ptr⟩

/-- Project out all instructions between load and increment, assuming
    they preserve registers 3 through 6 and the live list. Recheck the
    exit even at fuel zero, so a truncated traversal fails. -/
def scan (m : Heap) (r : Reg) (fuel : Nat) : Option (List Write) := do
  let pc ← branch r
  if pc = 6872 then some [] else
    if pc ≠ 6809 then none else
      match fuel with
      | 0 => none
      | fuel+1 =>
        let (_,w) ← loaded m r
        let more ← bump m r
        return w :: (← scan m more fuel)

theorem traverse (region : Allocated b) (small : n ≤ 64) (ok : Ready r b i n)
    {left fuel : Nat} (exactSize : i + left = n) (enough : left ≤ fuel) :
    scan m r fuel = FillBuffer.load (FillHeap.view b m n) i left := by
  induction left generalizing r i fuel with
  | zero =>
    have stop := exits ok (by omega) small
    rw [scan.eq_def,stop]
    simp [show ¬ i < n by omega,FillBuffer.load]
  | succ left ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have live : i < n := by omega
      have inside : i < 64 := by omega
      obtain ⟨t,inc,ready⟩ := next ok inside m
      have rest := ih ready (fuel := fuel) (by omega) (by omega)
      rw [scan,exits ok (by omega) small]
      simp [live,fetch region ok.ptr ok.index inside,inc,rest,FillBuffer.load,
        FillBuffer.read,FillHeap.view,inside]
      cases fields b m i <;> rfl

def collect (m : Heap) (r : Reg) : Option (List Write) := do
  let s ← (setup.mapM decode).bind (run m r)
  scan m s.regs 64

theorem records (region : Allocated b) (ptr : r 6 = .raw b) (rep : Represents b m ws) :
    collect m r = some ws := by
  obtain ⟨t,init,_,zero,one,len,address⟩ := initialized ptr rep.count
  have bound : ws.length ≤ 64 := rep.live.2.1
  have start : Ready t.regs b 0 ws.length := ⟨zero,one,len,address⟩
  unfold collect
  rw [init]
  change scan m t.regs 64 = _
  rw [traverse region bound start (Nat.zero_add ws.length) bound]
  have read := FillHeap.readback rep
  simpa [FillHeap.consume,rep.count,rep.capacity,bound] using read

/-- A corollary for the generated ordered fill records, with arbitrary
    contents of all unused words. This statement abstracts the intervening
    reserve writes and calls, not their results or admission. -/
theorem planned (p : SwapExecution.Pool) (amount : Nat) (region : Allocated b)
    (ptr : r 6 = .raw b) (old : Heap) :
    ∃ t, FillHeap.publish b (FillHeap.init b old) (SwapExecution.posted p amount) = some t ∧
      collect t r = some (SwapExecution.posted p amount) := by
  obtain ⟨t,published,rep,_⟩ := FillHeap.materialized p amount b old
  exact ⟨t,published,records region ptr rep⟩

theorem independent {other : Heap} (region : Allocated b) (ptr : r 6 = .raw b)
    (first : Represents b m ws) (second : Represents b other ws) :
    collect m r = collect other r := by
  rw [records region ptr first,records region ptr second]

end SoraSwap.FillReader
