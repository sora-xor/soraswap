/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildInstall

/-! Resolve the live request at a recorded dispatch. The address is a
public contract literal supplied by the host registry. The binding bytes
come from the calling image. All six registers are read at this cut. -/
namespace SoraSwap.CodeC10ChildRequest
open CodeC10ChildSchema (Spec)
open CodeC10ChildCapture (Tape Captured capture)
open CodeC10Guest (execute current State)
open CodeC10GuestHistory (Occurrence entry)
open CodeC10GuestCalls (Invocation)
open CodeC10ControlStep (Bank fetchAt)
open CodeC10MemoryPort (ReadPort single fetch)
open CodeC10TargetRows (Call)
open CodeC10Image (File)
open CodeC10BytePC (Word)
open NoritoChecksum (Bytes)

def equalBytes (port : ReadPort) (w : Word) (bs : Bytes) :=
  w.toNat ≠ 0 ∧ w.toNat + bs.length < 2^64 ∧
    (List.range bs.length).all fun i => port (w.toNat+i) == some (bs[i]?.getD 0).toBitVec

instance (port : ReadPort) (w : Word) (bs : Bytes) : Decidable (equalBytes port w bs) := by
  unfold equalBytes; infer_instance

def Destination (b : Bank) (count top : Nat) :=
  let a := (b 14).toNat
  (b 15).toNat = count ∧ 0 < count ∧ count ≤ 8192 ∧ a % 8 = 0 ∧ a + 8*count < 2^64 ∧
    ((0x100000 ≤ a ∧ a + 8*count ≤ 0x200000) ∨ (0x300000 ≤ a ∧ a + 8*count ≤ top))

instance (b : Bank) (count top : Nat) : Decidable (Destination b count top) := by
  unfold Destination; dsimp only; infer_instance

def Binding (f : File) (c : Call) (address : String) (b : Bank) (port : ReadPort) :=
  (ClientEcho.utf8 address).length = 60 ∧
  equalBytes port (b 10) (PointerEnvelope.wrap 6 (ClientEcho.utf8 address)) ∧
  (b 11).toNat = CodeC10Literals.start f c.index - 48 ∧
  equalBytes port (b 11) (PointerEnvelope.wrap 9 (CodeC10Literals.payload f c.index))

instance (f : File) (c : Call) (address : String) (b : Bank) (port : ReadPort) :
    Decidable (Binding f c address b port) := by unfold Binding; infer_instance

def extract (f : File) (top : Nat) (c : Call) (address : String) (s : Spec) (count : Nat)
    (b : Bank) (port : ReadPort) (read : Nat → Option Word) : Option Tape := do
  guard (Binding f c address b port ∧ (b 13).toNat = s.width ∧ Destination b count top)
  capture s port read (b 12).toNat

def request (j : Invocation) (v : Occurrence) (c : Call) (address : String)
    (s : Spec) (count : Nat) : Option Tape := do
  let st ← execute j.ctx j.root j.regs j.mem v.cut
  extract j.image.file (CodeC10Guest.top j.ctx.gas) c address s count
    (current st) (single st.space) (fetch st.space)

variable {j : Invocation} {v : Occurrence} {vs : List Occurrence} {c : Call}
  {address : String} {s : Spec} {count : Nat} {t : Tape} {port : ReadPort} {w : Word}
  {bs : Bytes}

theorem byteAt (ok : equalBytes port w bs) {i : Nat} {x : UInt8} (hit : bs[i]? = some x) :
    port (w.toNat+i) = some x.toBitVec := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have eq := List.all_eq_true.mp ok.2.2 i (List.mem_range.mpr lt)
  simpa [hit] using eq

structure Live (j : Invocation) (v : Occurrence) (c : Call) (address : String)
    (s : Spec) (count : Nat) (t : Tape) (st : State) : Prop where
  before : v.cut < j.steps
  state : execute j.ctx j.root j.regs j.mem v.cut = some st
  syscall : fetchAt j.image.file st.trail.frame.pc = some (.syscall 0xa9)
  site : v = entry v.cut st 0xa9
  registers : v.regs = current st
  target : Binding j.image.file c address v.regs (single st.space)
  input : (v.regs 13).toNat = s.width
  result : Destination v.regs count (CodeC10Guest.top j.ctx.gas)
  arguments : Captured s (single st.space) (fetch st.space) (v.regs 12).toNat t

theorem live (ran : j.calls = some vs) (hit : v ∈ vs) (id : v.id = 0xa9)
    (ok : request j v c address s count = some t) : ∃ st, Live j v c address s count t st := by
  obtain ⟨_,i,lt,st,key,atCut,fetched,rfl⟩ := (CodeC10GuestCalls.enumerates ran).mp hit
  change key = 0xa9 at id
  subst key
  simp only [request,entry,atCut,Option.bind_eq_bind,Option.bind_some,extract,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,g,got⟩ := ok
  simp only [guard] at g
  split at g
  case isFalse => contradiction
  rename_i checked
  exact ⟨st,lt,atCut,fetched,rfl,rfl,checked.1,checked.2.1,checked.2.2,
    CodeC10ChildCapture.exact got⟩

theorem mirrored {k : Invocation} (same : CodeC10GuestIsolation.Same j k) :
    CodeC10MemoryPort.Mirrors Eq (request j v c address s count)
      (request k v c address s count) := by
  intro x pass
  cases same with
  | @replace m h =>
    obtain ⟨st,ran,got⟩ := Option.bind_eq_some_iff.mp pass
    obtain ⟨f,init,run⟩ := Option.bind_eq_some_iff.mp ran
    have eq := CodeC10GuestPrivacy.start (c := j.ctx) (r := j.root) (b := j.regs) (h f init)
    obtain ⟨other,run',same⟩ := CodeC10GuestPrivacy.follows eq st run
    refine ⟨x,Option.bind_eq_some_iff.mpr ⟨other,
      Option.bind_eq_some_iff.mpr ⟨f,init,run'⟩,?_⟩,rfl⟩
    rw [CodeC10GuestPrivacy.bank same,CodeC10MemoryPort.views same.space,
      CodeC10MemoryPort.loads same.space] at got
    exact got

theorem unchanged {k : Invocation} (same : CodeC10GuestIsolation.Same j k) :
    request j v c address s count = request k v c address s count := by
  cases h : request j v c address s count with
  | some x =>
    obtain ⟨_,pass,rfl⟩ := mirrored same x h
    exact pass.symm
  | none =>
    cases b : request k v c address s count with
    | none => rfl
    | some y =>
      obtain ⟨_,pass,_⟩ := mirrored same.symm y b
      rw [h] at pass
      contradiction

end SoraSwap.CodeC10ChildRequest
