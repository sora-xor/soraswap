/- SPDX-License-Identifier: Apache-2.0 -/
import C10Authority
import SoraSwap.CodeC10GuestLedger

/-! Replay target_tolerance_bps, including its private assert_initialized_impl call,
against the certified N3x hub. The five service replies are synthetic. The last
result is an opaque ABI word. Integer payload decoding is outside this example. -/
namespace GuestSample
open SoraSwap
open CodeC10BytePC (Word)
open CodeC10Guest (Context result)
open CodeC10GuestISA (Host Reply set)
open CodeC10WordMemory (store bytes)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def root : CodeC10Image.Root := ⟨"target_tolerance_bps",11856,0⟩

def start : CodeC10ControlStep.Bank := fun i => match i with
  | 12 => 0x100000
  | 13 => 1
  | _ => 0

-- The guest loads each unpacked handle from offset 8. Only the guest
-- can move it from the synthetic reply buffer to the root result table.
def unpack (base : Nat) (value : Word) : Reply :=
  ⟨[(10,BitVec.ofNat 64 base)], [store base 1,store (base+8) value]⟩

def answers (initialized : Bool) : Host := fun n id b _ => do
  match n,id with
  | 0,0x50 =>
    guard (b 10 = 11952) -- HubInitialized
    return set 10 0x120000
  | 1,0x10036 =>
    guard (b 10 = 12046 ∧ b 11 = 0x120000) -- int schema and raw value
    return unpack 0x110000 (if initialized then 12141 else 0x123450)
  | 2,0x1010a =>
    guard (b 10 = (if initialized then 12141 else 0x123450) ∧ b 11 = 12141)
    return set 10 (if initialized then 1 else 0)
  | 3,0xe0 =>
    guard (initialized = false)
    return ⟨[],[]⟩
  | 3,0x50 =>
    guard (initialized = true)
    guard (b 10 = 15436) -- TargetToleranceBps
    return set 10 0x120020
  | 4,0x10036 =>
    guard (b 10 = 12046 ∧ b 11 = 0x120020)
    return unpack 0x110020 0x123458
  | _,_ => none

def context (initialized : Bool) : Context :=
  ⟨⟨raw0,roots0,certified0⟩,100000,answers initialized⟩

-- Ten instructions through the call, 28 in the helper including its
-- return, 14 more in the getter before the final return check.
def replay (initialized : Bool) :=
  result (context initialized) root start (fun _ => 0xa5) 52

example : root ∈ (context true).image.directory := by
  exact List.mem_of_getElem? (i := 6) rfl

example : (replay true).map (fun packet => (packet.range,bytes packet.byteAt 0)) =
    some (⟨0x100000,0x100008⟩,[0x58,0x34,0x12,0,0,0,0,0]) := by
  decide +kernel

-- With the false reply the helper actually reaches the abort service.
-- It cannot return a successful packet from the getter.
example :
    ((CodeC10Guest.execute (context false) root start (fun _ => 0xa5) 36).bind fun s =>
      CodeC10ControlStep.tick raw0 s.trail.frame (CodeC10Guest.current s)) =
        some (.aborted 4) ∧ (replay false).isSome = false := by
  decide +kernel

end GuestSample

/-! A synthetic service transcript for the real cover.policy_manager.fund_reserve
entry and its move_asset helper. Handles are fixtures. No ledger is modified. -/
namespace GuestWrite
open SoraSwap
open CodeC10Guest (Context execute result current)
open CodeC10GuestISA (Host Reply set)
open CodeC10WordMemory (store bytes applyStore)
open CodeC10BytePC (Word index)
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def root : CodeC10Image.Root := ⟨"fund_reserve",4908,1⟩

def start : CodeC10ControlStep.Bank := fun i => match i with
  | 10 => 0x101000 -- argument table
  | 12 => 0x100000 -- root Unit result
  | 11 | 13 => 1
  | _ => 0

def initial := applyStore (fun _ => 0xa5) (store 0x101000 0x130040)

def unpack (base : Nat) (value : Word) : Reply :=
  ⟨[(10,BitVec.ofNat 64 base)], [store base 1,store (base+8) value]⟩

def expected : List Word := [0x140010,0x140020,0x140030,0x140040,0]

-- The only interpretation of the four published handles used in this test.
def decoder : CodeC10HostFrame.Decoder 2 :=
  ⟨fun i => decide (10 ≤ i ∧ i ≤ 14),fun h => match h.toNat with
    | 0x140010 => some (.account 0)
    | 0x140020 => some (.account 1)
    | 0x140030 => some (.asset 7)
    | 0x140040 => some (.amount 25)
    | _ => none⟩

def transfer (b : CodeC10ControlStep.Bank) := do
  let r ← CodeC10HostFrame.decode decoder 0x2c b
  let .transfer src dst q := r.op.action | none
  return (r.op.asset,src.val,dst.val,q,r.dataspace)

-- After the transfer the entry adds the amount to its recorded reserve.
def answers (accept : Bool) : Host := fun n id b _ => do
  match n,id with
  | 0,0x1014e => -- amount > zero
    guard (b 10 = 0x130040 ∧ b 11 = 22636)
    return set 10 1
  | 1,0xa4 => return set 10 0x130010 -- authority
  | 2,0x50 =>
    guard (b 10 = 22921) -- CoverAccount
    return set 10 0x120000
  | 3,0x10036 =>
    guard (b 10 = 19529 ∧ b 11 = 0x120000)
    return unpack 0x110000 0x130020
  | 4,0xe0 | 9,0xe0 =>
    guard (b 10 = 0x130010)
    return set 10 0x140010
  | 5,0xe0 | 10,0xe0 =>
    guard (b 10 = 0x130020)
    return set 10 0x140020
  | 6,0x5f => -- different accounts
    guard (b 10 = 0x140020 ∧ b 11 = 0x140010)
    return set 10 0
  | 7,0x50 =>
    guard (b 10 = 24777) -- CoverSettlementAsset
    return set 10 0x120020
  | 8,0x10036 =>
    guard (b 10 = 24877 ∧ b 11 = 0x120020)
    return unpack 0x110020 0x130030
  | 11,0xe0 =>
    guard (b 10 = 0x130030)
    return set 10 0x140030
  | 12,0xe0 =>
    guard (b 10 = 0x130040)
    return set 10 0x140040
  | 13,0xe0 =>
    guard (b 10 = 0)
    return set 10 0
  | 14,0x2c =>
    guard (accept ∧ CodePublish.frame id b = expected)
    return ⟨[],[]⟩
  | 15,0x50 =>
    guard (b 10 = 25072) -- CoverReserveBalance
    return set 10 0x120040
  | 16,0x10036 =>
    guard (b 10 = 21881 ∧ b 11 = 0x120040)
    return unpack 0x110040 0x130050
  | 17,0x10143 => -- recorded balance + amount
    guard (b 10 = 0x130050 ∧ b 11 = 0x130040)
    return set 10 0x130060
  | 18,0x10035 =>
    guard (b 10 = 21881)
    return set 10 0x130070
  | 19,0x51 =>
    guard (b 10 = 25072 ∧ b 11 = 0x130070)
    return ⟨[],[]⟩
  | _,_ => none

def context (accept : Bool) : Context :=
  ⟨⟨raw11,roots11,certified11⟩,100000,answers accept⟩

-- Execute up to, but excluding, the transfer. Inspect only the current bank.
def inspect (x : CodeC10Policy.Loaded) (s : CodeC10Guest.State) := do
  guard (CodeC10ControlStep.fetchAt x.file s.trail.frame.pc = some (CodeC10Word.Inst.syscall 0x2c))
  guard (index x.file s.trail.frame.pc = some 2049 ∧ s.ordinal = 14)
  guard (CodePublish.frame 0x2c (current s) = expected)
  transfer (current s)

def Reached (c : Context) (r : CodeC10Image.Root) :=
  ∃ s card, execute c r start initial 82 = some s ∧
    CodeC10ByteAssets.Write compiled targetCalls c.image r s.trail .transfer card ∧
    index c.image.file s.trail.frame.pc = some 2049 ∧
    CodePublish.frame 0x2c (current s) = expected ∧
    transfer (current s) = some (7,0,1,25,none)

set_option maxHeartbeats 400000 in
theorem bound (c : Context) (r : CodeC10Image.Root) (here : c.image ∈ compiled)
    (entry : r ∈ c.image.directory)
    (run : (execute c r start initial 82).bind (inspect c.image) = some (7,0,1,25,none)) :
    Reached c r := by
  obtain ⟨s,ran,seen⟩ := Option.bind_eq_some_iff.mp run
  simp only [inspect,bind,Option.bind_eq_some_iff] at seen
  obtain ⟨_,op,_,whereAt,_,args,decoded⟩ := seen
  simp [guard] at op whereAt args
  have found : CodeC10GuestAssets.At c.image r s 0x2c :=
    ⟨⟨c.gas,c.host,start,initial,82,ran⟩,op⟩
  obtain ⟨card,w⟩ := CodeC10GuestAssets.writer (op := .transfer)
    (CodeC10ByteAudit.checked imageCoverage) here entry found
  exact ⟨s,card,ran,w,whereAt.1,args,decoded⟩

-- The concrete transfer is one of the reviewed writes. Its source
-- binding, operand setup and uniqueness follow from the image proof.
example : Reached (context true) root :=
  bound (context true) root (List.mem_of_getElem? (i := 11) rfl)
    (List.mem_of_getElem? (i := 10) rfl) (by decide +kernel)

-- The helper and the root return only with a successful synthetic reply.
example : (result (context true) root start initial 127).map
    (fun p => (p.range,bytes p.byteAt 0)) = some (⟨0x100000,0x100008⟩,[0,0,0,0,0,0,0,0]) := by
  decide +kernel

example : (execute (context false) root start initial 83).isSome = false := by
  decide +kernel

def word (port : CodeC10MemoryPort.ReadPort) (a : Nat) := do
  let raw ← (List.range 8).mapM fun i => port (a+i)
  return NoritoChecksum.read (raw.map fun b => ⟨b⟩)

-- The value encoded for the reserve is the one the addition returned.
def stored (sum : Nat) : Host := fun n id b port => do
  if n = 18 then guard (word port (b 11).toNat = some sum)
  answers true n id b port

example : (result {context true with host := stored 0x130060} root start initial 127).isSome ∧
    (result {context true with host := stored 0x130050} root start initial 127).isNone := by
  decide +kernel

open CodeC10GuestCalls (Invocation Origin place)
open CodeC10GuestTree (Principal Closed)
open CodeC10GuestHistory (Occurrence)

def funding (accept : Bool) : Invocation :=
  ⟨⟨"cover.policy_manager.fund_reserve",true,.assetOps,plan148⟩,
    context accept,root,start,initial,127⟩

def onlyTransfer : List Occurrence → Bool
  | [v] => v.id == 0x2c && v.cut == 82 && v.ordinal == 14 &&
    CodePublish.frame v.id v.regs == expected &&
    transfer v.regs == some (7,0,1,25,none)
  | _ => false

def Exact (j : Invocation) :=
  ∃ p, Closed compiled bundle targetCalls j [] [p] ∧
    p.site.visit.cut = 82 ∧ p.site.visit.ordinal = 14 ∧
    CodePublish.frame p.site.visit.id p.site.visit.regs = expected ∧
    transfer p.site.visit.regs = some (7,0,1,25,none)

theorem exactTransfer (j : Invocation) (origin : Origin compiled bundle j)
    (check : j.calls.any onlyTransfer) : Exact j := by
  cases h : j.calls with
  | none => rw [h] at check; contradiction
  | some vs =>
    rw [h] at check
    match vs with
    | [] | _::_::_ => contradiction
    | [v] =>
      change onlyTransfer [v] = true at check
      simp only [onlyTransfer,Bool.and_eq_true,beq_iff_eq] at check
      obtain ⟨⟨⟨⟨id,cut⟩,ordinal⟩,args⟩,value⟩ := check
      exact ⟨⟨[],place j v⟩,⟨origin,_,h,.write .transfer id .nil⟩,cut,ordinal,args,value⟩

-- Check the entire journal, including the steps after the transfer.
example : Exact (funding true) :=
  exactTransfer (funding true)
    ⟨List.mem_of_getElem? (i := 62) rfl,
      List.mem_of_getElem? (i := 11) rfl,List.mem_of_getElem? (i := 10) rfl,rfl⟩
    (by decide +kernel)

example : (funding false).calls.isSome = false := by decide +kernel

open CodeC10GuestQueue (Window reads send replay)
open CodeC10HostFrame (decode)

-- Apply the live register window to a synthetic global asset and two
-- funded account slots in the reference ledger. Only the sender has funds.
def settleFunding (w : Window) (amount : Nat) := do
  let windows := [w]
  let opening : Ledger.State 2 := ⟨fun _ => .closed,fun _ => amount,
    fun _ i => if i.val = 0 then amount else 0⟩
  let fees : CodeC10HostQueue.Pricing 2 :=
    ⟨fun _ => some 3,fun _ => some 8,⟨1,72⟩⟩
  let queue : CodeC10HostQueue.State 2 := ⟨CodeC10Queue.empty,⟨⟨0,0⟩,false⟩⟩
  let out ← CodeC10GuestLedger.settle (some fun _ => some .global) fees (fun _ _ => true)
    queue opening windows [⟨decoder,⟨0,some ⟨1,1⟩,some 7⟩⟩]
  return (out.ledger.balance 7 0,out.ledger.balance 7 1,out.ledger.supply 7,out.charges)

def payment : CodeC10HostFrame.Request 2 := ⟨⟨7,.transfer 0 1 25⟩,none,none⟩

theorem fundingResult (w : Window) (ok : decode decoder w.id w.regs = some payment) :
    settleFunding w 25 = some (0,25,25,[3]) ∧ settleFunding w 24 = none := by
  simp only [settleFunding,CodeC10GuestLedger.settle,reads,replay,send,ok]
  decide +kernel

def settlement (j : Invocation) : Prop :=
  ∃ v, j.calls = some [v] ∧
    settleFunding ⟨v.id,v.regs⟩ 25 = some (0,25,25,[3]) ∧
    settleFunding ⟨v.id,v.regs⟩ 24 = none

def paymentCheck (j : Invocation) := do
  let [v] ← j.calls | none
  decode decoder v.id v.regs

theorem paid (j : Invocation) (ok : paymentCheck j = some payment) : settlement j := by
  cases h : j.calls with
  | none => simp [paymentCheck,h] at ok
  | some vs =>
    match vs with
    | [] | _::_::_ => simp [paymentCheck,h] at ok
    | [v] =>
      refine ⟨v,h,fundingResult _ ?_⟩
      simpa [paymentCheck,h] using ok

def matchesPayment (r : Option (CodeC10HostFrame.Request 2)) : Bool :=
  match r with
  | some ⟨⟨a,.transfer x y q⟩,none,none⟩ =>
    a == 7 && x == 0 && y == 1 && q == 25
  | _ => false

theorem identified (r : Option (CodeC10HostFrame.Request 2))
    (ok : matchesPayment r) : r = some payment := by
  rcases r with _|⟨⟨a,op⟩,home,space⟩
  · contradiction
  cases op <;> try contradiction
  cases home <;> cases space <;> try contradiction
  simp only [matchesPayment,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := ok
  rfl

example : settlement (funding true) :=
  paid (funding true) (identified (paymentCheck (funding true)) (by decide +kernel))

end GuestWrite
