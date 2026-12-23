/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameMachine
import SoraSwap.CodeC10FrameWords
import SoraSwap.CompactField

/-! A synthetic image with one public method and one private helper.
The caller initializes both stack slots before transferring control.
The helper must still fill every byte of its own result. The synthetic
host reads the argument through the byte port and supplies three stores. -/
namespace SoraSwap.CodeC10FrameChecks
open CodeC10Image (File Root Certified)
open CodeC10Guest (Context State)
open CodeC10ControlStep (Bank)
open CodeC10BytePC (Word)
open CodeC10Region (Memory)
open CodeC10WordMemory (store applyStore bytes load)
open CodeC10MemoryPort (fetch)
open CodeC10FrameMachine (execute result)
open NoritoChecksum (Bytes little)
open CompactField (pack vector)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def entry : Root := ⟨"test",0,0⟩

private def padding (n : Nat) : Bytes := (List.replicate n [1,0]).flatten

private def publicRow : Bytes :=
  pack (pack entry.method.toUTF8.data.toList) ++ padding 11 ++ pack (little 8 entry.address)

private def descriptor (address : Nat) : Bytes :=
  let single := pack ([0x43,0x53,0x31,0] ++ little 8 1 ++ [5,0])
  pack (little 8 address) ++ pack (little 4 16) ++ single ++ single

private def body : Bytes :=
  padding 2 ++ pack (little 32 CodeC10Header.abi) ++ pack (little 8 0) ++ padding 4 ++
    pack (vector [publicRow]) ++ pack (vector [descriptor 0,descriptor 60]) ++ padding 4

private def raw (xs : Bytes) := xs.foldr (fun b n => b.toNat + 256 * n) 0

private def header : Bytes :=
  let crc := CodeC10Header.fold body.length (raw body) NoritoChecksum.mask.toNat
  let pad := (4 - body.length % 4) % 4
  little 15 0x0101004d5649 ++ [1] ++ little 32 CodeC10Header.abi ++
    little 4 0x52544e43 ++ little 4 (40 + body.length) ++ little 23 CodeC10Header.frame ++
    little 8 body.length ++ little 8 (crc ^^^ NoritoChecksum.mask.toNat) ++ [2] ++ body ++
    little 4 0x424c544c ++ little 4 1 ++ little 4 pad ++ little 4 8 ++
    little 7 24 ++ [1] ++ little (8 + pad) 0

private def words : List CodeC10Word.Inst := [
  -- Save the return link and root result pointer, reserve 16 bytes.
  .immediate 0x20 20 1 0,.immediate 0x20 21 12 0,.immediate 0x20 31 31 (-16),
  -- Fill both stack words from the root argument and enter the helper.
  .immediate 0x30 14 10 0,.store 14 31 0,.store 14 31 8,
  .immediate 0x20 10 31 0,.immediate 0x20 12 31 8,.jal 1 7,
  -- Copy the delivered word to the root result table and restore x1 and sp.
  .immediate 0x30 14 10 0,.store 14 21 0,.immediate 0x20 10 21 0,
  .immediate 0x20 31 31 16,.immediate 0x20 1 20 0,.immediate 0x48 0 1 0,
  -- The helper loads the argument, requests stores and returns.
  .immediate 0x30 15 10 0,.syscall 0xe0,.immediate 0x20 10 12 0,.immediate 0x48 0 1 0]

def file : File :=
  let xs := header ++ words.flatMap fun w => little 4 (CodeC10Word.encode w)
  ⟨"frame",xs.length,raw xs,header.length⟩

theorem certified : Certified file [entry] :=
  CodeC10Image.certify 0 5 [[]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def source : Word := 0x1122334455667788
def patched : Word := 0x112233bbaa667788

def start : Bank := fun i => match i with
  | 10 => 0x100000
  | 12 => 0x200000
  | 11 | 13 => 1
  | _ => 0

def initial := applyStore (fun _ => 0xa5) (store 0x100000 source)

def frame : CodeC10FrameAccess.Frame :=
  ⟨⟨0x30fff0,0x310000⟩,⟨0x100000,0x100008⟩,⟨0x200000,0x200008⟩,1⟩

def ctx (full : Bool) : Context :=
  ⟨⟨file,[entry],certified⟩,1000,fun n id b read => do
    let a := (b 10).toNat
    let r := (b 12).toNat
    guard (n = 0 ∧ id = 0xe0 ∧ b 15 = source)
    guard (read a = some 0x88 ∧ read (a+7) = some 0x11 ∧ read r = none)
    let value := store r (b 15)
    -- Leave byte 2 unwritten when full is false. The final store straddles
    -- the earlier halves, replacing offsets 3 and 4.
    return ⟨[],[⟨⟨r,r+(if full then 4 else 2)⟩,value.byteAt⟩,
      ⟨⟨r+4,r+8⟩,fun i => value.byteAt (4+i)⟩,
      ⟨⟨r+3,r+5⟩,fun i => if i = 0 then 0xaa else 0xbb⟩]⟩⟩

theorem setup (full : Bool) : CodeC10Guest.setup (ctx full) entry start = some frame := by
  exact (show CodeC10Guest.setup (ctx true) entry start = some frame by decide +kernel)

theorem separate : CodeC10FrameLedger.separate frame := by
  unfold CodeC10FrameLedger.separate
  decide

theorem same (full : Bool) (m : Memory) (n : Nat) :
    result (ctx full) entry start m n = CodeC10Guest.result (ctx full) entry start m n :=
  CodeC10FrameMachine.returns (setup full) separate m n

theorem success :
    (result (ctx true) entry start initial 18).map (fun p => (p.range,bytes p.byteAt 0)) =
      some (⟨0x200000,0x200008⟩,[0x88,0x77,0x66,0xaa,0xbb,0x33,0x22,0x11]) := by
  decide +kernel

def helper : CodeC10FrameAccess.Frame :=
  ⟨⟨0x30ffe0,0x30fff0⟩,⟨0x30fff0,0x30fff8⟩,⟨0x30fff8,0x310000⟩,1⟩

-- The result location was already initialized in the parent. Its suspended
-- log still contains the unpatched word while the child returns.
def beforeReturn (s : State) : Bool :=
  match s.space.frames with
  | [child,parent] =>
    decide (child.desc = helper) &&
      (CodeC10MemoryPort.pop s.space (CodeC10Guest.current s)).isSome &&
      CodeC10LastWrite.word parent.writes 0x30fff8 == some source &&
      load s.space.mem 0x30fff0 == source && load s.space.mem 0x30fff8 == patched
  | _ => false

private theorem atReturn :
    (CodeC10Guest.execute (ctx true) entry start initial 12).map beforeReturn =
      some true := by decide +kernel

def Nested (run : Option State) :=
  ∃ s child parent out,
    run = some s ∧
    s.space.frames = [child,parent] ∧
    CodeC10MemoryPort.pop s.space (CodeC10Guest.current s) = some out ∧
    CodeC10LastWrite.word parent.writes 0x30fff8 = some source ∧
    CodeC10LastWrite.word parent.writes 0x30fff0 = some source ∧
    fetch s.space 0x30fff0 = some source ∧
    CodeC10LastWrite.word child.writes 0x30fff8 = some patched ∧
    CodeC10FrameWords.Returned child parent [] s.space.mem out 0x30fff8 ∧
    fetch out 0x30fff8 = some patched

private theorem sound {run : Option State}
    (okRun : ∀ s, run = some s → CodeC10FrameMachine.Valid (ctx true) frame initial s)
    (h : run.map beforeReturn = some true) : Nested run := by
  obtain ⟨s,ran,seen⟩ := Option.map_eq_some_iff.mp h
  have ok := okRun s ran
  unfold beforeReturn at seen
  split at seen
  · rename_i child parent slots
    simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isSome_iff_exists,beq_iff_eq] at seen
    obtain ⟨⟨⟨⟨desc,⟨out,step⟩⟩,prior⟩,arg⟩,value⟩ := seen
    refine ⟨s,child,parent,out,ran,slots,step,prior,?_⟩
    have shape : s.space = ⟨child::parent::[],s.space.mem⟩ := by rw [← slots]
    unfold CodeC10FrameMachine.Valid at ok
    rw [shape] at ok step
    obtain ⟨loaded,port⟩ := CodeC10FrameWords.argument (j := 0) ok (by rw [desc]; decide)
    have result := CodeC10FrameWords.returned (j := 0) ok step (by rw [desc]; decide)
    simp only [desc,helper,Nat.zero_mul,Nat.add_zero] at loaded port
    have atResult : child.desc.results.start + 0*8 = 0x30fff8 := by rw [desc]; rfl
    rw [atResult] at result
    exact ⟨loaded.word.trans (congrArg some arg),by rw [shape,port,arg],
      result.child.word.trans (congrArg some value),result,
      result.fetch.trans (congrArg some value)⟩
  · contradiction

theorem nested : Nested (CodeC10Guest.execute (ctx true) entry start initial 12) :=
  sound (fun _ => CodeC10FrameMachine.valid (setup true) separate) atReturn

-- After the pop the projected stack and the root argument table contain
-- zeros. The parent's read port still reconstructs the patched word.
def resumed (s : State) : Bool :=
  match s.space.frames with
  | [parent] =>
    load s.space.mem 0x30fff8 == 0 && load s.space.mem 0x100000 == 0 &&
    s.space.mem 0x80 == 0xa5 &&
    CodeC10LastWrite.word parent.writes 0x30fff8 == some patched &&
    fetch (CodeC10FrameReader.view (CodeC10FrameTrim.args frame initial) s.space) 0x30fff8 ==
      some patched
  | _ => false

theorem masked :
    (execute (ctx true) entry start initial 13).map resumed = some true := by
  decide +kernel

-- In the original execution byte 2 happens to match the requested
-- result because of the caller's earlier store. The child has no writer
-- for it and cannot return, even though all eight physical bytes match.
def missing (s : State) : Bool :=
  match s.space.frames with
  | [child,parent] =>
    load s.space.mem 0x30fff8 == patched &&
    CodeC10LastWrite.word parent.writes 0x30fff8 == some source &&
    (CodeC10LastWrite.lookup child.writes 0x30fffa).isNone &&
    (CodeC10LastWrite.word child.writes 0x30fff8).isNone &&
    (CodeC10MemoryPort.pop s.space (CodeC10Guest.current s)).isNone
  | _ => false

theorem gap :
    (CodeC10Guest.execute (ctx false) entry start initial 12).map missing = some true ∧
    (execute (ctx false) entry start initial 12).isSome = true ∧
    (execute (ctx false) entry start initial 13).isNone = true ∧
    (result (ctx false) entry start initial 18).isNone = true := by
  decide +kernel

end SoraSwap.CodeC10FrameChecks
