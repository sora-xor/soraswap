/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10GuardedImage
import SoraSwap.CodeC10Data
import SoraSwap.CodeC10ComputeFailure
import SoraSwap.CodeMoveImage

/-!
C10 images of the six additional private payment helpers. Each checked
block includes any continuation placed after the return. A helper with
an abort also requires the exact six-word handler at its own jump target.
-/
namespace SoraSwap.CodeC10Special
open CodeC10Image (File text)
open CodeC10Policy (Loaded)
open CodeC10Literals (Within kind size start data body metadata)
open CodeC10Header (part)
open CodeMoveSpec (Kind)

def kinds : List Kind := [.cover,.seed,.margin,.operators,.options,.perps]

structure Site where
  owner : String
  entry : Nat
  transfer : Nat
  handler : Nat
  table : Nat
  count : Nat
  frame : Nat
  zero : Nat
  length : Nat
  deriving DecidableEq, Repr

/-- Word offsets and literal indices are local to the owning file. The
    seed program has no handler. Only seed, options and perps use a zero
    literal. The membership check excludes the other nine kinds here. -/
def site : Kind → Site
  | .cover => ⟨"cover.policy_manager",1996,2049,37,2,3,64,0,67⟩
  | .seed => ⟨"launchpad.liquidity_executor",461,501,0,0,3,64,19,63⟩
  | .margin => ⟨"margin.portfolio_margin",1958,2042,368,17,14,80,0,128⟩
  | .operators => ⟨"operators.registry",1273,1322,238,2,0,80,0,64⟩
  | .options => ⟨"options.factory",4884,4941,557,4,1,64,44,71⟩
  | .perps => ⟨"perps.perps_engine",9022,9104,1048,25,1,80,0,114⟩
  | _ => ⟨"",0,0,0,0,0,0,0,0⟩

def row (c : CodeCatalog.Card) :=
  (c.name,c.owner,c.pc,c.op,CodeC10Helper.params c,c.terms)

def key (k : Kind) :=
  (k.name,(site k).owner,(site k).transfer,AssetAccess.Op.transfer,k.params,k.terms)

set_option synthInstance.maxSize 512
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem catalog :
    (CodeC10Catalog.book.filter fun c => CodeC10Helper.helper c &&
      (kinds.map fun k => (site k).owner).contains c.owner).map row = kinds.map key ∧
    (kinds.map fun k => (site k).owner).Nodup := by decide +kernel

/-- All fifteen private payment cards are covered exactly once between
    the two families, including the source parameter and term lists. -/
theorem partition :
    (CodeC10Catalog.book.filter CodeC10Helper.helper).map
      (fun c => (c.name,CodeC10Helper.params c,c.terms)) =
      CodeMoveSpec.kinds.map (fun k => (k.name,k.params,k.terms)) ∧
    (CodeC10Guarded.kinds.map CodeC10Guarded.Kind.source ++ kinds).Nodup ∧
    ∀ k ∈ CodeMoveSpec.kinds, k ∈ CodeC10Guarded.kinds.map CodeC10Guarded.Kind.source ++ kinds := by
  decide +kernel

def coverWords : List Nat :=
  [0x20ffffc0,0x3167c008,0x3137c010,0x313fc018,0x3147c020,0x314fc028,0x31bfc030,0x31c7c038,
   0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x20560000,0x600000e0,0x205a8000,0x2055c000,
   0x600000e0,0x6000005f,0x20b28000,0x23ad8001,0x2040002a,0x23354001,0x40300004,0x205a0000,
   0x34500002,0x4607f840,0x3450002e,0x60000050,0x205a8000,0x3450002f,0x60010036,0x30428008,
   0x20380000,0x20560000,0x205dc000,0x20620000,0x206a4000,0x2071c000,0x600000e0,0x207a8000,
   0x2052c000,0x600000e0,0x205a8000,0x20530000,0x600000e0,0x20628000,0x20534000,0x600000e0,
   0x206a8000,0x20538000,0x600000e0,0x20728000,0x2053c000,0x6000002c,0x20b00000,0x30efc008,
   0x31b74000,0x20574000,0x35580003,0x3037c010,0x303fc018,0x3047c020,0x304fc028,0x30bfc030,
   0x30c7c038,0x20ffc040,0x48004000]

def seedWords : List Nat :=
  [0x20ffffc0,0x3167c008,0x313fc010,0x3147c018,0x314fc020,0x31bfc028,0x31c7c030,0x20da8000,
   0x30c6c000,0x30bec008,0x304ec010,0x3046c018,0x20520000,0x34580013,0x6001014e,0x41500026,
   0x20b00000,0x20ad8000,0x40a80017,0x20380000,0x20560000,0x205dc000,0x20624000,0x206a0000,
   0x2071c000,0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,0x600000e0,
   0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,0x600000e0,0x20728000,0x2053c000,
   0x6000002c,0x20b00000,0x30efc008,0x31b74000,0x20574000,0x35580003,0x303fc010,0x3047c018,
   0x304fc020,0x30bfc028,0x30c7c030,0x20ffc040,0x48004000,0x20560000,0x600000e0,0x205a8000,
   0x2055c000,0x600000e0,0x6000005f,0x20b28000,0x23a58001,0x20ad0000,0x4607ffd4]

def marginWords : List Nat :=
  [0x20ffffb0,0x3167c008,0x312fc010,0x3137c018,0x313fc020,0x3147c028,0x314fc030,0x31bfc038,
   0x31c7c040,0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x3046c018,0x31c7c048,0x34500000,
   0x205fc048,0x20600001,0x60010035,0x205a8000,0x34500018,0x60000056,0x60000050,0x20b28000,
   0x20a80000,0x0fa5aa00,0x41a00049,0x20b00000,0x20ad8000,0x2038000f,0x232d4001,0x40280004,
   0x2059c000,0x34500011,0x4607f9a8,0x31c7c048,0x34500000,0x205fc048,0x20600001,0x60010035,
   0x205a8000,0x34500018,0x60000056,0x60000050,0x203a8000,0x20b00000,0x0fa1ec00,0x40a00042,
   0x2059c000,0x34500019,0x60010036,0x303a8008,0x20300010,0x20518000,0x600000f0,0x20b28000,
   0x20a00001,0x31a58000,0x313d8008,0x20a58000,0x30b50000,0x40b0003c,0x303d0008,0x20300000,
   0x2055c000,0x205a4000,0x2061c000,0x206a0000,0x20718000,0x600000e0,0x207a8000,0x2052c000,
   0x600000e0,0x205a8000,0x20530000,0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,
   0x20538000,0x600000e0,0x20728000,0x2053c000,0x6000002c,0x20b00000,0x30efc008,0x31b74000,
   0x20574000,0x3558000e,0x302fc010,0x3037c018,0x303fc020,0x3047c028,0x304fc030,0x30bfc038,
   0x30c7c040,0x20ffc050,0x48004000,0x31c7c048,0x34500000,0x205fc048,0x20600001,0x60010035,
   0x205a8000,0x34500015,0x60000056,0x60000050,0x20b28000,0x20980000,0x0f95a600,0x20ac8000,
   0x4607ffad,0x20c00010,0x20560000,0x600000f0,0x20b28000,0x20a80000,0x31ad8000,0x20a58000,
   0x4607ffc4,0x20c0000f,0x20480001,0x40480004,0x205e0000,0x34500011,0x4607f94c,0x4607ffd6]

def operatorsWords : List Nat :=
  [0x20ffffb0,0x3167c008,0x312fc010,0x3137c018,0x313fc020,0x3147c028,0x314fc030,0x31bfc038,
   0x31c7c040,0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x3046c018,0x20560000,0x600000e0,
   0x205a8000,0x2055c000,0x600000e0,0x6000005f,0x20b28000,0x23ad8001,0x20380013,0x232d4001,
   0x40280004,0x2059c000,0x34500002,0x4607fbda,0x20380000,0x20560000,0x205dc000,0x20624000,
   0x206a0000,0x2071c000,0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,
   0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,0x600000e0,0x20728000,
   0x2053c000,0x6000002c,0x20b00000,0x30efc008,0x31b74000,0x20574000,0x35580000,0x302fc010,
   0x3037c018,0x303fc020,0x3047c028,0x304fc030,0x30bfc038,0x30c7c040,0x20ffc050,0x48004000]

def optionsWords : List Nat :=
  [0x20ffffc0,0x3167c008,0x3137c010,0x313fc018,0x3147c020,0x314fc028,0x31bfc030,0x31c7c038,
   0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x20524000,0x3458002c,0x6001014e,0x4050002b,
   0x20560000,0x600000e0,0x205a8000,0x2055c000,0x600000e0,0x6000005f,0x20b28000,0x23ad8001,
   0x2040002a,0x23354001,0x40300004,0x205a0000,0x34500004,0x4607eefc,0x34500028,0x60000050,
   0x205a8000,0x34500029,0x60010036,0x30428008,0x20380000,0x20560000,0x205dc000,0x20620000,
   0x206a4000,0x2071c000,0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,0x20530000,
   0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,0x600000e0,0x20728000,
   0x2053c000,0x6000002c,0x20b00000,0x30efc008,0x31b74000,0x20574000,0x35580001,0x3037c010,
   0x303fc018,0x3047c020,0x304fc028,0x30bfc030,0x30c7c038,0x20ffc040,0x48004000]

def perpsWords : List Nat :=
  [0x20ffffb0,0x3167c008,0x312fc010,0x3137c018,0x313fc020,0x3147c028,0x314fc030,0x31bfc038,
   0x31c7c040,0x20da8000,0x30c6c000,0x30bec008,0x304ec010,0x3046c018,0x20520000,0x34580000,
   0x6001010e,0x40500042,0x20560000,0x600000e0,0x205a8000,0x2055c000,0x600000e0,0x6000005f,
   0x20b28000,0x23ad8001,0x40a80039,0x20520000,0x34580000,0x6001010f,0x20b28000,0x35380018,
   0x232d8001,0x40280004,0x2059c000,0x34500019,0x4607e0b6,0x20520000,0x600000e0,0x20580000,
   0x20600000,0x20680000,0x20700001,0x60010140,0x203a8000,0x2042c000,0x20b00000,0x0eaa2c00,
   0x40a80031,0x20300010,0x20518000,0x600000f0,0x20b28000,0x20a80001,0x31ad8000,0x313d8008,
   0x20ad8000,0x30b54000,0x40b00030,0x30b54008,0x203d8000,0x20300000,0x20560000,0x205dc000,
   0x20624000,0x2069c000,0x20718000,0x600000e0,0x207a8000,0x2052c000,0x600000e0,0x205a8000,
   0x20530000,0x600000e0,0x20628000,0x20534000,0x600000e0,0x206a8000,0x20538000,0x600000e0,
   0x20728000,0x2053c000,0x6000002c,0x20b00000,0x30efc008,0x31b74000,0x20574000,0x35580001,
   0x302fc010,0x3037c018,0x303fc020,0x3047c028,0x304fc030,0x30bfc038,0x30c7c040,0x20ffc050,
   0x48004000,0x20300010,0x20518000,0x600000f0,0x20b28000,0x20a00000,0x31a58000,0x31458008,
   0x20ad8000,0x4607ffd0,0x35400018,0x20280001,0x40280004,0x205a0000,0x34500019,0x4607e06b,
   0x3438009e,0x4607ffcc]

def words : Kind → List Nat
  | .cover => coverWords
  | .seed => seedWords
  | .margin => marginWords
  | .operators => operatorsWords
  | .options => optionsWords
  | .perps => perpsWords
  | _ => []

structure Program where
  main : List Nat
  abort : List Nat
  deriving DecidableEq, Repr

def program (k : Kind) : Program :=
  ⟨words k,if k = .seed then [] else CodeC10ComputeFailure.stub.map CodeC10Word.encode⟩

theorem inventory :
    (kinds.flatMap words).length = 507 ∧
    (kinds.flatMap fun k => (program k).abort).length = 30 ∧
    ∀ k ∈ kinds, (program k).main.length = (site k).length ∧
      (site k).frame = CodeMoveImage.frame k ∧
      (site k).handler + (program k).abort.length ≤ (site k).entry ∧
      (site k).entry ≤ (site k).transfer ∧
      (program k).main.count 0x6000002c = 1 ∧
      (program k).main[(site k).transfer - (site k).entry]? = some 0x6000002c ∧
      (program k).main.count 0x48004000 = 1 := by
  decide +kernel

def extract (f : File) (k : Kind) : Program :=
  let slice := fun pc n => (List.range' pc n).map (CodeFlow.fetch (text f))
  ⟨slice (site k).entry (site k).length, slice (site k).handler (program k).abort.length⟩

def signature (f : File) (k : Kind) :=
  let args := CodeMoveImage.arguments k
  CodeC10Literals.callable f ⟨(site k).entry,(site k).frame,args.length,1⟩ args [[6]]

/-- The margin helper tests for a vault at the market key. It does not
    decode this account or compare it with the two supplied accounts. -/
def fields (f : File) : Kind → Bool
  | .cover => decide (CodeC10Data.valid f ⟨46,"CoverSettlementAsset",none,47,.asset⟩)
  | .options => decide (CodeC10Data.valid f ⟨40,"OptFactorySettlementAsset",none,41,.asset⟩)
  | .margin => decide (CodeC10Data.valid f ⟨24,"MarketCollateralAsset",some 0,25,.asset⟩ ∧
      CodeC10Literals.mapName f 21 "MarketCollateralVault" ∧
      (⟨"MarketCollateralVault",some .name,.scalar .account⟩ : StateLayout.Field) ∈
        StateLayout.fields f.owner)
  | _ => true

def numbers (f : File) (k : Kind) :=
  match k with
  | .seed | .options => decide (CodeC10Literals.numeric f (site k).zero ⟨.quantity,0,0⟩)
  | .perps => decide (CodeC10Literals.numeric f (site k).zero ⟨.integer,0,0⟩ ∧
      CodeC10Literals.numeric f 158 ⟨.quantity,0,0⟩ ∧ CodeC10Literals.scalar f 24 = some k.error)
  | _ => true

/-- The external C10 reader recomputes all pointer digests. Lean checks
    the selected digest and table, including the matching CNTR row. -/
def digest : Kind → Nat
  | .cover => 0xa32f5e1baf31f83f36d135d9373f7bd9c4b79a173d36adbb30418408aa5f84a0
  | .margin => CodeC10ComputeFailure.digest .margin
  | .operators => 0xb5a5e2d1a0c1d53950ae79454475084012b67b6ed0c3efbb873c5c04cc9e658d
  | .options => 0x91bcde84c5a32457959aec4fe3cbc55887e75e569dbe601d58f2681828fd13e8
  | .perps => CodeC10ComputeFailure.digest .perps
  | _ => 0

def declared (f : File) (k : Kind) : Bool := Id.run do
  let i := (site k).table
  let row : CodeC10Header.Header := ⟨size f i - 40,part f.raw (body f i) (size f i - 40)⟩
  let some h := metadata f 11 | return false
  let some (n,rows) := CodeMoveError.vector h | return false
  return CodeMoveError.findRow k row n rows false && CodeMoveError.inspect k row

def errorLiteral (f : File) (k : Kind) :=
  let i := (site k).table
  let n := size f i
  Within f i ∧ kind f i = 0 ∧ 40 ≤ n ∧ n < 65536 ∧
    part f.raw (start f i) 5 = 0x010900 ∧
    part f.raw (start f i + 5) 1 = n / 256 ∧ part f.raw (start f i + 6) 1 = n % 256 ∧
    part f.raw (data f i) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f i + 23) 8 = n - 40 ∧ part f.raw (data f i + 39) 1 = 2 ∧
    declared f k = true ∧ part f.raw (data f i + 31) 8 = CodeC10Guarded.checksum f i ∧
    part f.raw (data f i + n) 32 = digest k

instance (f : File) (k : Kind) : Decidable (errorLiteral f k) := by
  unfold errorLiteral; dsimp only; infer_instance

def check (f : File) (k : Kind) :=
  decide (k ∈ kinds ∧ f.owner = (site k).owner ∧
    (site k).entry + (site k).length ≤ (text f).size ∧
    extract f k = program k ∧ signature f k = true ∧
    CodeC10Literals.scalar f (site k).count = some 1 ∧
    fields f k = true ∧ numbers f k = true ∧ (k ≠ .seed → errorLiteral f k))

structure Verified (f : File) (k : Kind) : Prop where
  member : k ∈ kinds
  owner : f.owner = (site k).owner
  extent : (site k).entry + (site k).length ≤ (text f).size
  code : extract f k = program k
  abi : signature f k = true
  count : CodeC10Literals.scalar f (site k).count = some 1
  reads : fields f k = true
  literals : numbers f k = true
  error : k ≠ .seed → errorLiteral f k

theorem verified {f : File} {k : Kind} (ok : check f k = true) : Verified f k := by
  obtain ⟨a,b,c,d,e,g,h,i,j⟩ := of_decide_eq_true ok
  exact ⟨a,b,c,d,e,g,h,i,j⟩

def scan (files : List Loaded) (k : Kind) :=
  (files.any fun x => x.file.owner == (site k).owner) &&
    files.all fun x => x.file.owner != (site k).owner || check x.file k

structure Bundle (files : List Loaded) : Prop where
  present : ∀ k ∈ kinds, ∃ x ∈ files, Verified x.file k
  all : ∀ k ∈ kinds, ∀ x ∈ files, x.file.owner = (site k).owner → Verified x.file k

theorem bundled {files : List Loaded} (ok : kinds.all (scan files) = true) : Bundle files := by
  have pass (k : Kind) (hit : k ∈ kinds) := List.all_eq_true.mp ok k hit
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,
    bne_iff_ne,beq_iff_eq] at pass
  have all (k : Kind) (hit : k ∈ kinds) (x : Loaded) (mem : x ∈ files)
      (name : x.file.owner = (site k).owner) :=
    verified (((pass k hit).2 x mem).resolve_left (fun ne => ne name))
  refine ⟨fun k hit => ?_,all⟩
  obtain ⟨x,mem,name⟩ := (pass k hit).1
  exact ⟨x,mem,all k hit x mem name⟩

end SoraSwap.CodeC10Special
