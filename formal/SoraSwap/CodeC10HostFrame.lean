/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Queue
import SoraSwap.CodeC10Exposure

/-!
Read a C10 principal syscall from its post-publication registers. The
decoder abstracts typed pointer validation. It accepts the SoraSwap
registration profile (SALE, fractional 28, Once) and retains the
explicit domain. The actual policy lookup is performed at queue time.
-/
namespace SoraSwap.CodeC10HostFrame
open CodePublicFrame (Reader reader recover)
open CodeC10Policy (Loaded)
open CodeC10Events (Event Valid service)
open CodeC10Dispatch (Table)
open CodePolicy (number)
open CodePublish (frame)
open AssetAccess (Op)

abbrev Word := BitVec 64
abbrev Bank := Nat → Word

inductive Value (n : Nat) where
  | account (id : Fin n)
  | asset (id : Ledger.Asset)
  | amount (q : Nat)
  | blob (name : String)
  | domain (id : String)
  | dataspace (id : Nat)

structure Decoder (n : Nat) where
  readable : Nat → Bool
  read : Word → Option (Value n)

structure Request (n : Nat) where
  op : Ledger.Op n
  home : Option String
  dataspace : Option Nat

variable {n : Nat}

def Decoder.account (d : Decoder n) (w : Word) : Option (Fin n) := do
  let .account id ← d.read w | none
  return id

def Decoder.asset (d : Decoder n) (w : Word) : Option Ledger.Asset := do
  let .asset id ← d.read w | none
  return id

def Decoder.amount (d : Decoder n) (w : Word) : Option Nat := do
  let .amount q ← d.read w | none
  return q

def Decoder.space (d : Decoder n) (w : Word) : Option (Option Nat) := do
  if w = 0 then return none
  let .dataspace id ← d.read w | none
  return some id

def Decoder.registration (d : Decoder n) (b : Bank) : Option String := do
  let .blob name ← d.read (b 11) | none
  guard (name = "SALE" ∧ b 12 = 29 ∧ b 13 = 1)
  let .domain id ← d.read (b 14) | none
  return id

def visible (d : Decoder n) (id : Nat) :=
  d.readable 10 && d.readable 11 && d.readable 12 &&
    ((id == 0x22 || id == 0x23) || (d.readable 13 && d.readable 14))

def decode (d : Decoder n) (id : Nat) (b : Bank) : Option (Request n) := do
  guard (visible d id)
  match id with
  | 0x20 =>
    let a ← d.asset (b 10)
    let dom ← d.registration b
    return ⟨⟨a,.registerOnce⟩,some dom,none⟩
  | 0x22 =>
    let dst ← d.account (b 10)
    let a ← d.asset (b 11)
    let q ← d.amount (b 12)
    return ⟨⟨a,.mint dst q⟩,none,none⟩
  | 0x23 =>
    let src ← d.account (b 10)
    let a ← d.asset (b 11)
    let q ← d.amount (b 12)
    return ⟨⟨a,.burn src q⟩,none,none⟩
  | 0x2c =>
    let src ← d.account (b 10)
    let dst ← d.account (b 11)
    let a ← d.asset (b 12)
    let q ← d.amount (b 13)
    let ds ← d.space (b 14)
    return ⟨⟨a,.transfer src dst q⟩,none,ds⟩
  | _ => none

def release (e : Event Word String) := do
  let r ← CodeC10Selection.prepare e.image.file e.machine.a (CodeC10Origin.stop e.card) e.card.count
  let t ← CodeC10Publish.run e.machine.p r
    (CodeC10Publish.words e.image.file e.card.pc (number e.card.op))
  return t.reg

def read (d : Decoder n) (e : Event Word String) :=
  (release e).bind (decode d (number e.card.op))

def viewed (e : Event Word String) (b : Bank) : CodePublicFrame.Packet :=
  (e.card.op,some ((frame (number e.card.op) b).map e.machine.view))

/-- Conditions on the literal, architectural zero and pointer publication.
No premise about which register holds the scope or registration constants. -/
structure Abi (d : Decoder n) (e : Event Word String) : Prop where
  zero : e.card.op = .transfer → e.machine.a.zero = 0
  null : e.card.op = .transfer → e.machine.p.publish 4 0 = 0
  sale : e.card.op = .register → CodeC10Publish.Sale e.image.file →
    d.read (e.machine.p.literal 69) = some (Value.blob "SALE")
  spec : e.card.op = .register → e.machine.p.number 29 = 29
  once : e.card.op = .register → e.machine.p.number 1 = 1

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
  {d : Decoder n} {e : Event Word String} {b : Bank} {r : Reader n}

/-- The compiler supplies an omitted dataspace and the three fixed sale
parameters. The home domain still comes from the launch request. -/
def Constants (d : Decoder n) (op : Op) (b : Bank) :=
  match op with
  | .register => d.read (b 11) = some (Value.blob "SALE") ∧ b 12 = 29 ∧ b 13 = 1
  | .transfer => b 14 = 0
  | .mint | .burn => True

theorem window (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (abi : Abi d e) :
    ∃ b, release e = some b ∧ service e = viewed e b ∧ Constants d e.card.op b := by
  obtain ⟨_,checked⟩ := CodeC10Entry.find ok.delivery.writers.checked valid.file
  obtain ⟨choice,packet,_⟩ := checked.operands e.card valid.record
  obtain ⟨bank,t,prepared,_,ran,log,result⟩ :=
    CodeC10Origin.delivered choice packet e.machine.a e.machine.p
  refine ⟨t.reg,by simp [release,prepared,ran],?_,?_⟩
  · simp only [service,CodeC10Events.observed,CodeC10Visible.observe,prepared,ran,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.map_some,viewed]
  have regs := result.registers
  have inputs := result.order.symm.trans log
  cases op : e.card.op with
  | mint | burn => trivial
  | transfer =>
    rw [op] at regs inputs
    have scope : bank 14 = e.machine.a.zero := by
      have last := congrArg List.getLast? inputs
      simp [CodeOrigin.input,op,number,CodePublish.inputs,frame,CodeSelection.eval] at last
      exact last
    simp [frame,number,CodeC10Publish.expected] at regs
    exact regs.2.2.2.2.trans (by rw [scope,abi.zero op,abi.null op])
  | register =>
    rw [op] at regs
    have sale := abi.sale op (packet.registration (by rw [op]; rfl))
    simp [frame,number,CodeC10Publish.expected] at regs
    exact ⟨by rw [regs.2.1]; exact sale,regs.2.2.1.trans (abi.spec op),
      regs.2.2.2.1.trans (abi.once op)⟩

/-- Require correspondence only at typed pointer reads the syscall uses.
The protection bit is checked separately by the decoder. -/
def Typed (d : Decoder n) (r : Reader n) (e : Event Word String) (b : Bank) :=
  let account (i : Nat) := d.account (b i) = r.account (e.machine.view (b i))
  let asset (i : Nat) := d.asset (b i) = r.asset (e.machine.view (b i))
  let amount (i : Nat) := d.amount (b i) = AssetNumber.quantity (e.machine.view (b i))
  match e.card.op with
  | .register => asset 10 ∧ d.read (b 14) = some (Value.domain (e.machine.view (b 14)))
  | .mint | .burn => account 10 ∧ asset 11 ∧ amount 12
  | .transfer => account 10 ∧ account 11 ∧ asset 12 ∧ amount 13

def expected (p : CodePublicFrame.Packet) (o : Ledger.Op n) : Request n :=
  ⟨o,CodeC10Exposure.domain p,none⟩

theorem decoded (constants : Constants d e.card.op b)
    (typed : Typed d r e b) (see : visible d (number e.card.op) = true)
    {o : Ledger.Op n} (ok : recover r (viewed e b) = some o) :
    decode d (number e.card.op) b = some (expected (viewed e b) o) := by
  simp only [decode,see,guard,↓reduceIte,Option.bind_eq_bind,Option.pure_def,Option.bind_some]
  unfold Typed at typed
  unfold viewed at ok ⊢
  cases op : e.card.op <;> rw [op] at constants typed
  all_goals simp [frame,number,op,recover,Option.bind_eq_some_iff] at ok
  case register =>
    obtain ⟨a,id,rfl⟩ := ok
    obtain ⟨name,spec,once⟩ := constants
    simp [number,typed.1,id,Decoder.registration,name,spec,once,guard,typed.2,
      expected,CodeC10Exposure.domain,frame]
  case mint | burn =>
    obtain ⟨a,id,i,user,q,amt,rfl⟩ := ok
    simp [number,typed.1,typed.2.1,typed.2.2,id,user,amt,expected,CodeC10Exposure.domain]
  case transfer =>
    obtain ⟨a,id,i,src,j,dst,q,amt,rfl⟩ := ok
    have zero : d.space (b 14) = some none := by rw [show b 14 = 0 from constants]; rfl
    simp [number,typed.1,typed.2.1,typed.2.2.1,typed.2.2.2,id,src,dst,amt,zero,
      expected,CodeC10Exposure.domain]

structure Ready (d : Decoder n) (r : Reader n) (e : Event Word String) : Prop where
  abi : Abi d e
  publicArgs : visible d (number e.card.op) = true
  typed : ∀ b, release e = some b → Typed d r e b

theorem request (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (ready : Ready d r e) {o : Ledger.Op n}
    (input : recover r (service e) = some o) :
    read d e = some (expected (service e) o) := by
  obtain ⟨b,found,packet,constants⟩ := window ok valid ready.abi
  rw [packet] at input
  rw [read,found,Option.bind_some,packet]
  exact decoded constants (ready.typed b found) ready.publicArgs input

theorem hidden (closed : visible d (number e.card.op) = false) :
    read d e = none := by
  simp [read,decode,closed,guard]

theorem wrongQuantity (bad : d.amount (b 13) = none) :
    decode d 0x2c b = none := by
  simp [decode,bad]

theorem wrongDomain (bad : d.read (b 14) = none) :
    decode d 0x20 b = none := by
  have refused : d.registration b = none := by
    cases val : d.read (b 11) with
    | none => simp [Decoder.registration,val]
    | some v => cases v <;> simp [Decoder.registration,val,bad]
  simp [decode,refused]

end SoraSwap.CodeC10HostFrame
