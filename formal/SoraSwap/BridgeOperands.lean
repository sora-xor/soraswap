/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgePredecessors
import SoraSwap.CodeC10DeliveryValue

/-! Decode comparison operands through the current guest read port.
A successful modeled service must agree with the reference reply on
its supported inputs. The host can still reject for permissions, gas or
other runtime checks. Heap publication preserves a validated pointer.
Literal publication is outside this account path. -/
namespace SoraSwap.BridgeOperands
open CodeC10Image (File raw)
open CodeC10BytePC (Word)
open CodeC10ControlStep (Bank fetchAt fall)
open CodeC10GuestISA (Action Reply lower update set)
open CodeC10Guest (Context State step current action advance commit reply adjust)
open CodeC10MemoryPort (ReadPort single fetch)
open CodeC10WordMemory (effective)
open CodeC10Literals (start finish numeric)
open CodeC10ChildCapture (pointer)
open BridgePredecessors (interior expected)
open NoritoChecksum (Bytes)
open IdSyntax (Profile)

def account (p : Profile) (port : ReadPort) (w : Word) :=
  CodeC10DeliveryValue.pointer p port .account w

def reference (p : Profile) (id : Nat) (b : Bank) (port : ReadPort) : Option Reply := do
  match id with
  | 0x1010a =>
    let x ← pointer port (b 10) .integer
    let y ← pointer port (b 11) .integer
    return set 10 (if x.m = y.m then 1 else 0)
  | 0xe0 =>
    guard (0x100000 ≤ (b 10).toNat)
    return ⟨[],[]⟩
  | 0x5f =>
    let x ← account p port (b 10)
    let y ← account p port (b 11)
    return set 10 (if x = y then 1 else 0)
  | _ => none

/-- Check only the service actually used at this instruction. Reject
a missing reply, a malformed operand, extra registers or a memory write. -/
def responds (p : Profile) (c : Context) (s : State) (id : Nat) :=
  (reference p id (current s) (single s.space)).any fun want =>
    (reply c s (.service id)).any fun got =>
      got.regs == want.regs && got.stores.isEmpty

def agrees (p : Profile) (c : Context) (s : State) : Nat → Bool
  | 1771 => responds p c s 0x1010a
  | 1815 | 1818 => responds p c s 0xe0
  | 1819 => responds p c s 0x5f
  | _ => true

def zeroWord (f : File) := BitVec.ofNat 64 (start f 4 - 48)
def literal (f : File) := NoritoChecksum.little (finish f 4 - start f 4)
  (CodeC10Header.part f.raw (start f 4) (finish f 4 - start f 4))

def Mapped (f : File) (port : ReadPort) :=
  let a := (zeroWord f).toNat
  a ≠ 0 ∧ CodeC10ArgumentBytes.envelope (fun i => (port i).getD 0) a = some (literal f) ∧
    a + (literal f).length < 2^64 ∧
    (List.range (literal f).length).all (fun i => (port (a+i)).isSome) = true

def Integer (port : ReadPort) (w : Word) (home : Nat) :=
  pointer port w .integer = some ⟨.integer,home,0⟩

def HeapAccount (p : Profile) (port : ReadPort) (w : Word) (bs : Bytes) :=
  0x100000 ≤ w.toNat ∧ w.toNat + bs.length ≤ 0x210000 ∧ account p port w = some bs

def Home (f : File) (home : Nat) (s : State) :=
  Mapped f (single s.space) ∧ ∃ w,
    fetch s.space (effective (current s) 31 160) = some w ∧ Integer (single s.space) w home

/-- Bind the home helper's return slot and the two account handles
before any register shuffles or publications. -/
def Inputs (p : Profile) (f : File) (home : Nat) (recipient vault : Bytes)
    (i : Nat) (s : State) :=
  (i = 1768 → Home f home s) ∧
  (i = 1814 → HeapAccount p (single s.space) (s.regs 9) recipient ∧
    HeapAccount p (single s.space) (s.regs 5) vault)

variable {f : File} {p : Profile} {c : Context} {port : ReadPort} {s u : State}
  {a : Action} {res : Reply} {i : Nat} {inst : CodeC10Word.Inst}

theorem mapped (ok : numeric f 4 ⟨.integer,0,0⟩) (h : Mapped f port) :
    Integer port (zeroWord f) 0 := by
  obtain ⟨nz,bytes,limit,access⟩ := h
  have parsed : NumericFrame.parse (literal f) = some ⟨.integer,0,0⟩ := ok.2
  simp only [Integer,pointer,guard,ite_eq_left nz,bind,pure,Option.bind_some,bytes,
    limit,access,and_self,parsed,↓reduceIte]
  rfl

theorem constant (ok : numeric f 4 ⟨.integer,0,0⟩) :
    lower f (.literal 0x34 11 4) = some (.constant 11 (zeroWord f)) := by
  have good := ok.1.1
  have low := good.2.2.1
  have startAt : 48 ≤ start f 4 := by
    unfold CodeC10Literals.first CodeC10Literals.base CodeC10Header.directory at low
    omega
  simp [lower,good,ok.1.2.1,startAt,zeroWord]

theorem data (go : step c s = some u) (atPC : fetchAt c.image.file s.trail.frame.pc = some inst)
    (op : lower c.image.file inst = some a)
    (linear : ∀ vote, CodeC10ControlStep.execute c.image.file s.trail.frame vote inst =
      fall s.trail.frame) (ordinary : a ≠ .leave)
    (computes : ∀ r, reply c s a = some r → r = res) (empty : res.stores = []) :
    u.regs = update (current s) res ∧ u.space = s.space := by
  simp only [step,commit,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at go
  obtain ⟨dest,move,act,select,r,resp,q,store,z,adjusted,rfl⟩ := go
  simp only [action,atPC,Option.bind_some,op,Option.some.injEq] at select
  subst act
  have eq := computes _ resp
  subst r
  simp only [advance,CodeC10ControlStep.tick,atPC,Option.bind_some,linear,
    fall,CodeC10ByteTrace.extend,Option.some.injEq] at move
  subst dest
  simp only [empty,CodeC10MemoryPort.writes,Option.some.injEq] at store
  subst q
  refine ⟨rfl,?_⟩
  cases a <;> first | contradiction | exact (Option.some.inj adjusted).symm

theorem service {id : Nat} (host : responds p c s id = true)
    (model : reference p id (current s) (single s.space) = some res)
    (empty : res.stores = []) :
    ∀ r, reply c s (.service id) = some r → r = res := by
  intro r got
  simp only [responds,model,got,Option.any_some,Bool.and_eq_true,beq_iff_eq,
    List.isEmpty_iff] at host
  cases r
  cases res
  simp_all only

end SoraSwap.BridgeOperands
