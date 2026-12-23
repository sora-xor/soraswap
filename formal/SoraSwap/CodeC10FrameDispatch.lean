/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameTree

/-! Synthetic synchronous dispatch. An image with two public methods
supplies the guest instructions, literal table and CS1 descriptors.
The binding payload, registry, address, child choice and host replies are
fixtures. This exercises the tree interpreter without a deployment audit. -/
namespace SoraSwap.CodeC10FrameDispatch
open CodeC10Image (File Root Certified)
open CodeC10GuestCalls (Invocation)
open CodeC10ChildSchema (Spec empty trade)
open CodeC10ChildTree (Choice Env Output)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentHeap (copy fresh)
open CodeC10ControlStep (Bank)
open CodeC10Region (Memory)
open CodeC10FrameTree (run)
open NoritoChecksum (Bytes little)
open CompactField (pack vector)

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def outer : Root := ⟨"relay",0,16⟩
def inner : Root := ⟨"swap_exact_in_base",56,1⟩
def owner := "dlmm.dlmm_pool"

private def padding (n : Nat) : Bytes := (List.replicate n [1,0]).flatten

private def publicRow (r : Root) (spec : Spec) : Bytes :=
  pack (pack r.method.toUTF8.data.toList) ++ padding 2 ++ pack spec.schema ++
    padding 8 ++ pack (little 8 r.address)

private def descriptor (r : Root) (spec : Spec) : Bytes :=
  pack (little 8 r.address) ++ pack (little 4 16) ++
    pack ([0x43,0x53,0x31,0] ++ little 8 spec.width ++
      spec.fields.flatMap (fun pair => [5,pair.2.toUInt8])) ++
    pack ([0x43,0x53,0x31,0] ++ little 8 1 ++ [6])

private def body : Bytes :=
  padding 2 ++ pack (little 32 CodeC10Header.abi) ++ pack (little 8 0) ++ padding 4 ++
    pack (vector [publicRow outer empty,publicRow inner trade]) ++
    pack (vector [descriptor outer empty,descriptor inner trade]) ++ padding 4

private def raw (xs : Bytes) := xs.foldr (fun b n => b.toNat + 256 * n) 0

-- Use a fixed test digest for the second public entry. This fixture
-- checks the binding layout and ordinal without claiming a deployed ID.
def fixtureDigest : Nat := 1 <<< 248

private def binding :=
  let fields := [32] ++ little 32 fixtureDigest ++ [4] ++ little 4 1
  let wire := little 23 CodeBinding.bindingTag ++ little 8 fields.length ++
    little 8 (NoritoChecksum.crc fields).toNat ++ [2] ++ fields
  PointerEnvelope.wrap 9 wire

private def header : Bytes :=
  let crc := CodeC10Header.fold body.length (raw body) NoritoChecksum.mask.toNat
  let size := binding.length + 16
  let pad := (4 - (body.length + size) % 4) % 4
  little 15 0x0101004d5649 ++ [1] ++ little 32 CodeC10Header.abi ++
    little 4 0x52544e43 ++ little 4 (40 + body.length) ++ little 23 CodeC10Header.frame ++
    little 8 body.length ++ little 8 (crc ^^^ NoritoChecksum.mask.toNat) ++ [2] ++ body ++
    little 4 0x424c544c ++ little 4 3 ++ little 4 pad ++ little 4 size ++
    little 8 40 ++ little 7 (40+binding.length) ++ [1] ++ little 7 (48+binding.length) ++ [1] ++
    binding ++ little 8 2 ++ little 8 1 ++ little pad 0

private def words : List CodeC10Word.Inst := [
  -- Relay. Keep its result pointer in x18. Pass the address and all
  -- five checked setup instructions before dispatch at instruction 8.
  .immediate 0x20 31 31 (-16),.immediate 0x20 18 12 0,.immediate 0x20 10 16 0,
  .literal 0x34 11 0,.immediate 0x20 12 17 0,.literal 0x35 13 1,
  .immediate 0x20 14 31 0,.literal 0x35 15 2,.syscall 0xa9,
  .store 0 18 0,.immediate 0x20 10 18 0,.immediate 0x20 11 15 0,
  .immediate 0x20 31 31 16,.immediate 0x48 0 1 0,
  -- Child. Load both fresh argument pointers before preparing a
  -- synthetic transfer with the first pointer as its quantity handle.
  .immediate 0x30 13 10 0,.immediate 0x30 16 10 8,.store 0 12 0,
  .immediate 0x20 18 12 0,.immediate 0x20 12 19 0,
  .immediate 0x20 11 20 0,.immediate 0x20 10 21 0,.syscall 0x2c,
  .immediate 0x20 10 18 0,.immediate 0x20 11 0 1,.immediate 0x48 0 1 0]

def file : File :=
  let xs := header ++ words.flatMap fun w => little 4 (CodeC10Word.encode w)
  ⟨owner,xs.length,raw xs,header.length⟩

private def labels : Nat := ((List.replicate 14 16) ++ List.replicate 11 1).foldr
    (fun m n => m + 32*n) 0

theorem certified : Certified file [outer,inner] :=
  CodeC10Image.certify labels 5 [[(0xa9,[1,2,3,4,5,6,7,8])],[(0x2c,[15,16,17,18,19,20,21])]]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def image : CodeC10Policy.Loaded := ⟨file,[outer,inner],certified⟩
def target : CodeC10TargetRows.Call :=
  ⟨⟨8,0,owner ++ "." ++ inner.method⟩,0,17,1,0,2,1,inner.method,inner.address⟩

theorem setup : CodeC10TargetRows.Bound file file fixtureDigest target ∧
    CodeC10ChildSchema.matchesRoot file target image inner trade := by decide +kernel

def address := "012345678901234567890123456789012345678901234567890123456789"
def other := "012345678901234567890123456789012345678901234567890123456780"

def caller : AssetAccess.Entry :=
  ⟨owner ++ "." ++ outer.method,true,.assetOps,.via target.site.name (.write .transfer)⟩

def callee : AssetAccess.Entry := ⟨target.site.name,true,.assetOps,.write .transfer⟩

def env : Env := ⟨[image],[caller,callee],[[target]],
  fun a => if a = address ∨ a = other then some owner else none⟩

def inputs : Memory :=
  let qty := NumericFrame.envelope ⟨.quantity,25,0⟩
  let minimum := NumericFrame.envelope ⟨.quantity,20,0⟩
  let quantities := copy (copy (fun _ => 0xa5) 0x110000 qty) 0x110080 minimum
  let lit := copy quantities (CodeC10Literals.start file target.index - 48) binding
  let dest := copy lit 0x101000 (PointerEnvelope.wrap 6 (ClientEcho.utf8 address))
  CodeC10ArgumentWords.write dest 0x100000 [0x110000,0x110080]

def parentRegs : Bank := fun i => match i with
  | 12 => 0x180000
  | 13 => 1
  | 16 => 0x101000
  | 17 => 0x100000
  | _ => 0

def parent : Invocation :=
  ⟨caller,⟨image,1000,fun ordinal id _ _ => do
    guard (ordinal = 0 ∧ id = 0xa9)
    return ⟨[],[]⟩⟩,outer,parentRegs,inputs,13⟩

def childRegs : Bank := fun i => match i with
  | 19 => 0x140030
  | 20 => 0x140020
  | 21 => 0x140010
  | _ => 0

def seed : Seed :=
  ⟨callee,⟨image,1000,fun ordinal id b _ => do
    guard (ordinal = 0 ∧ id = 0x2c ∧ b 13 = 0x200000 ∧ b 16 = 0x200058)
    return ⟨[],[]⟩⟩,inner,10,fresh,childRegs,fun _ => 0x5a⟩

def choice (a : String) (e : Seed) : List Choice := [.child a e []]

def observe (out : Output) : Option (List Nat) := do
  let [.node child []] := out.children | none
  let [p] := out.principals | none
  let [c] := p.callers | none
  let v := p.site.visit
  guard (child.root = inner ∧ p.site.root = inner ∧ c.root = outer)
  return [c.visit.id,c.pc,c.visit.cut,c.visit.ordinal,p.site.visit.id,p.site.pc,v.cut,v.ordinal,
    (v.regs 10).toNat,(v.regs 11).toNat,(v.regs 12).toNat,(v.regs 13).toNat,(v.regs 14).toNat,
    (v.regs 16).toNat]

theorem request :
    ((CodeC10FrameCalls.calls parent).bind fun xs => xs[0]?.bind fun v =>
      CodeC10FrameCalls.request parent v target address trade 1) =
      some ⟨[⟨.quantity,25,0⟩,⟨.quantity,20,0⟩],none⟩ := by decide +kernel

theorem transfer :
    (run env 2 parent (choice address seed)).bind observe =
      some [0xa9,8,8,0,0x2c,21,7,0,0x140010,0x140020,0x140030,0x200000,0,0x200058] := by
  decide +kernel

-- Both names resolve to the same owner. Only the exact byte spelling
-- visible at the call site can be substituted into the request.
theorem wrongAddress :
    env.resolve other = env.resolve address ∧ other ≠ address ∧
    (run env 2 parent (choice other seed)).isNone = true := by decide +kernel

theorem rejected :
    (run env 2 parent []).isNone = true ∧
    (run env 2 parent (choice address {seed with source := caller})).isNone = true ∧
    (run env 1 parent (choice address seed)).isNone = true ∧
    (run env 2 parent (choice address {seed with steps := 9})).isNone = true := by
  decide +kernel

theorem admitted : CodeC10FrameSetup.Admitted parent := by
  refine ⟨⟨⟨0x30fff0,0x310000⟩,⟨0,0⟩,⟨0x180000,0x180008⟩,1⟩,?_,?_⟩
  · decide +kernel
  · unfold CodeC10FrameLedger.separate
    decide

theorem equivalent (fuel : Nat) (choices : List Choice) :
    run env fuel parent choices = CodeC10ChildTree.run env fuel parent choices :=
  CodeC10FrameTree.equal admitted env fuel choices

end SoraSwap.CodeC10FrameDispatch
