/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Helper
import SoraSwap.CodeC10Literals
import SoraSwap.CodeMoveError
import SoraSwap.CodeEpochBlocks

/-!
The nine four-argument helpers with a quantity guard followed by a
self-transfer guard. Each callable has an 80-byte frame. The branch to
the shared error handler is relative to the actual image PC.
-/
namespace SoraSwap.CodeC10Guarded
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Literals (Within kind size start data body metadata)
open CodeC10Header (part)
open NoritoChecksum (mask)

inductive Kind where
  | auction | bridge | pool | hooks | escrow | farm | intents | sale | referral
  deriving DecidableEq, Repr

def kinds : List Kind := [.auction,.bridge,.pool,.hooks,.escrow,.farm,.intents,.sale,.referral]

def Kind.source : Kind → CodeMoveSpec.Kind
  | .auction => .auction
  | .bridge => .bridge
  | .pool => .pool
  | .hooks => .hooks
  | .escrow => .escrow
  | .farm => .farm
  | .intents => .intents
  | .sale => .sale
  | .referral => .referral

structure Site where
  owner : String
  entry : Nat
  handler : Nat
  zero : Nat
  table : Nat
  count : Nat
  deriving DecidableEq, Repr

def site : Kind → Site
  | .auction => ⟨"batch_amm.epoch_auction",2842,32,34,3,4⟩
  | .bridge => ⟨"bridge.sccp_bridge",3026,83,28,3,0⟩
  | .pool => ⟨"dlmm.dlmm_pool",4257,96,37,4,1⟩
  | .hooks => ⟨"dlmm_hooks.hook_manager",1722,36,22,2,3⟩
  | .escrow => ⟨"escrow.conditional_escrow",1185,414,20,6,1⟩
  | .farm => ⟨"farms.farm",1556,593,8,20,9⟩
  | .intents => ⟨"intents.settlement_router",1565,148,20,3,0⟩
  | .sale => ⟨"launchpad.sale_factory",7082,955,13,3,4⟩
  | .referral => ⟨"referral.registry",1573,205,1,2,0⟩

def card (k : Kind) : CodeCatalog.Card :=
  ⟨(site k).owner,if k = .intents then "move_asset" else "move_asset_if_needed",
    0,(site k).entry + 53,.transfer,6,
    [("source",.reg 24),("destination",.reg 23),("asset",.reg 9),("amount",.reg 8)]⟩

theorem listed (k : Kind) : k ∈ kinds := by cases k <;> decide

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem catalog :
    (kinds.map (fun k => (site k).owner)).Nodup ∧
    (CodeC10Catalog.book.filter fun c =>
      CodeC10Helper.helper c && (kinds.map fun k => (site k).owner).contains c.owner) =
      kinds.map card ∧
    ∀ k ∈ kinds, (card k).name = k.source.name ∧
      CodeC10Helper.params (card k) = k.source.params ∧ (card k).terms = k.source.terms := by
  decide +kernel

theorem member (k : Kind) : card k ∈ CodeC10Catalog.book ∧
    CodeC10Helper.helper (card k) = true := by
  have mem := List.mem_map_of_mem (f := card) (listed k)
  rw [← catalog.2.1] at mem
  obtain ⟨here,yes⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true] at yes
  exact ⟨here,yes.1⟩

structure Program where
  main : List Nat
  abort : List Nat
  deriving DecidableEq, Repr

/-- The only differences from the auction program are the literal slots,
    local error code and relative jump. Keep all other words identical. -/
def program (k : Kind) : Program :=
  let s := site k
  let w := CodeEpochBlocks.moveWords
  let jump := CodeC10Word.encode (.jal 0 ((s.handler : Int) - (s.entry + 31 : Nat)))
  let w := (w.set 15 (0x34580000 + s.zero)).set 26 (0x20380000 + k.source.error)
  let w := (w.set 30 (0x34500000 + s.table)).set 31 jump
  ⟨w.set 58 (0x35580000 + s.count),
   [0x600000e0,0x20600000,0x20680000,0x20700000,0x20780000,0x60000004]⟩

theorem inventory (k : Kind) :
    (program k).main.length = 68 ∧ (program k).abort.length = 6 ∧
    (site k).handler + 6 ≤ (site k).entry ∧
    (program k).main.count 0x6000002c = 1 ∧
    (program k).main[53]? = some 0x6000002c ∧
    (program k).main[67]? = some 0x48004000 := by
  cases k <;> decide +kernel

def extract (f : File) (k : Kind) : Program :=
  let slice := fun pc n => (List.range' pc n).map (CodeFlow.fetch (text f))
  ⟨slice (site k).entry 68, slice (site k).handler 6⟩

def declared (f : File) (k : Kind) : Bool := Id.run do
  let i := (site k).table
  let row : CodeC10Header.Header := ⟨size f i - 40,part f.raw (body f i) (size f i - 40)⟩
  let some h := metadata f 11 | return false
  let some (n,rows) := CodeMoveError.vector h | return false
  return CodeMoveError.findRow k.source row n rows false && CodeMoveError.inspect k.source row

/-- Pin the reviewed table digests. The C10 image reader separately
    recomputes each pointer digest before providing the files to Lean. -/
def digest : Kind → Nat
  | .auction => 0xed7a5ad0f85e446f58250a94fc5e9094a8b0cb066f990283e4866a6ebe59ab12
  | .bridge => 0xfffae48d37a0ed76e1eab25715052d1726edcb894e2a53ec7e254059c2c9eb58
  | .pool => 0x29cdbd8df830ec4c68c213bf977454999a38536630dca88d2528aa82bfd4af03
  | .hooks => 0xa36ac004a2ba4046e6f23814ffbc1d84049518d013524daad11c2d321f580f3a
  | .escrow => 0x79566d9579a1b9a8e17e30e0fb9b79f65ccbe1edc6e4cd634e76e94cecfd2df8
  | .farm => 0x57a4d0b745797f5934e368e94dc404c3d5b52f9382c9f539a24e5df671b051c7
  | .intents => 0x45f4a45591792cb113386cd88f88c874c5180225b0c20c45d057539fa738c9bf
  | .sale => 0xebce34b08a543981397967c7c824af11dfd0ee4140bbe98178fb17bfe8e49939
  | .referral => 0x7960306669f19c92b0b93a0424689646f00861571f5dca76042b8f42c5174989

def checksum (f : File) (i : Nat) :=
  let n := size f i - 40
  CodeC10Header.fold n (part f.raw (body f i) n) mask.toNat ^^^ mask.toNat

theorem checksum_eq (f : File) (i : Nat) :
    checksum f i = (NoritoChecksum.crc (CodeC10Header.octets (size f i - 40)
      (part f.raw (body f i) (size f i - 40)))).toNat := by
  simp only [checksum,CodeC10Header.folded,NoritoChecksum.crc,BitVec.toNat_xor]

/-- The table selected at abort must be the owner's declared enum with
    exactly one matching code and name, in a valid framed pointer. -/
def errorLiteral (f : File) (k : Kind) :=
  let i := (site k).table
  let n := size f i
  Within f i ∧ kind f i = 0 ∧ 40 ≤ n ∧ n < 65536 ∧
    part f.raw (start f i) 5 = 0x010900 ∧
    part f.raw (start f i + 5) 1 = n / 256 ∧ part f.raw (start f i + 6) 1 = n % 256 ∧
    part f.raw (data f i) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f i + 23) 8 = n - 40 ∧ part f.raw (data f i + 39) 1 = 2 ∧
    declared f k = true ∧ part f.raw (data f i + 31) 8 = checksum f i ∧
    part f.raw (data f i + n) 32 = digest k

instance (f : File) (k : Kind) : Decidable (errorLiteral f k) := by
  unfold errorLiteral; dsimp only; infer_instance

def signature (f : File) (k : Kind) :=
  CodeC10Literals.callable f ⟨(site k).entry,80,4,1⟩ [[5,7],[5,7],[5,8],[5,2]] [[6]]

def check (f : File) (k : Kind) :=
  decide (f.owner = (site k).owner ∧ (site k).entry + 68 ≤ (text f).size ∧
    extract f k = program k ∧ signature f k = true ∧
    CodeC10Literals.scalar f (site k).count = some 1 ∧
    CodeC10Literals.numeric f (site k).zero ⟨.quantity,0,0⟩ ∧ errorLiteral f k)

structure Verified (f : File) (k : Kind) : Prop where
  owner : f.owner = (site k).owner
  extent : (site k).entry + 68 ≤ (text f).size
  code : extract f k = program k
  abi : signature f k = true
  count : CodeC10Literals.scalar f (site k).count = some 1
  zero : CodeC10Literals.numeric f (site k).zero ⟨.quantity,0,0⟩
  error : errorLiteral f k

theorem verified {f : File} {k : Kind} (ok : check f k = true) : Verified f k := by
  obtain ⟨a,b,c,d,e,g,h⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d,e,g,h⟩

def scan (files : List Loaded) (k : Kind) :=
  (files.any fun x => x.file.owner == (site k).owner) &&
    files.all fun x => x.file.owner != (site k).owner || check x.file k

structure Bundle (files : List Loaded) : Prop where
  present : ∀ k, ∃ x ∈ files, Verified x.file k
  all : ∀ k, ∀ x ∈ files, x.file.owner = (site k).owner → Verified x.file k

theorem bundled {files : List Loaded} (ok : kinds.all (scan files) = true) : Bundle files := by
  have pass (k : Kind) := List.all_eq_true.mp ok k (listed k)
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,
    bne_iff_ne,beq_iff_eq] at pass
  have all (k : Kind) (x : Loaded) (mem : x ∈ files) (name : x.file.owner = (site k).owner) :=
    verified (((pass k).2 x mem).resolve_left (fun ne => ne name))
  refine ⟨fun k => ?_,all⟩
  obtain ⟨x,mem,name⟩ := (pass k).1
  exact ⟨x,mem,all k x mem name⟩

end SoraSwap.CodeC10Guarded
