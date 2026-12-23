/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10SeedMachine
import SoraSwap.CodeC10TargetRows

/-! The C10 launchpad executor uses eleven callable rows and 34 literals.
The state names, numeric values and error variants come from the seed
specification. The C10 directory, frame offsets and literal indices are
checked against the file consumed by the C10 machine. -/
namespace SoraSwap.CodeC10SeedABI
open CodeImage (File header)
open CodeC10SeedProgram (entry directory)
open CodeC10SeedMachine (constants symbol)
open CodeSeedMachine (Frame)
open CodeSeedABI (fields numbers errorTable)
open CodeC10Literals (metadata callable Within kind start size body data contents payload
  count schema stateKey mapName numeric scalar)
open CodeC10TargetRows (Binding)
open CodeC10Header (part next skip)
open CodeRouteRecord (sized identifier sameBytes vector)
open NoritoChecksum (Bytes crc read little)

def frames : List Frame := .ownerCheck :: .move :: CodeSeedBlocks.actions.map Frame.root

def arguments : Frame → List Bytes
  | .move => [[5,7],[5,7],[5,8],[5,2]]
  | .root .initSeed => [[5,13],[5,8],[5,8],[5,7],[5,7]]
  | .root .seed => [[5,2],[5,2]]
  | .root .permission => [[5,5],[5,3]]
  | .root .pause => [[5,0]]
  | _ => []

def results : Frame → List Bytes
  | .root .subject => [[5,7]]
  | .root .config => [[1,8,0,0,0],[5,13],[5,8],[5,8],[5,7],[5,7],[5,7],[5,7],[5,0]]
  | .root .state => [[1,5,0,0,0],[5,0],[5,2],[5,2],[5,2],[5,0]]
  | .root .main | .root .count => [[5,0]]
  | .root .seed => [[5,2]]
  | _ => [[6]]

def frameBytes : Frame → Nat
  | .ownerCheck => 48
  | .root .subject => 16
  | .root .config | .root .initSeed | .root .permission => 96
  | .root .state | .move => 64
  | .root .main | .root .count => 32
  | .root .seed => 128
  | .root .pause => 80

def shape (a : Frame) : CodeQuoteIR.Shape :=
  ⟨entry a,frameBytes a,(arguments a).length,(results a).length⟩

def signatures (f : File) :=
  ((metadata f 9).any fun h => 8 ≤ h.size && part h.raw 0 8 == frames.length) &&
    frames.all fun a => callable f (shape a) (arguments a) (results a)

def tag (a : CodeData.Field) := if a.ty = .integer then 0 else CodeData.fieldType a.ty

def typed (f : File) (a : CodeData.Field) :=
  a.key = none ∧ CodeSeedABI.layout a ∈ StateLayout.fields f.owner ∧
    stateKey f a.index a.name ∧ schema f a.schema (tag a)

instance (f : File) (a : CodeData.Field) : Decidable (typed f a) := by
  unfold typed
  infer_instance

def descriptor (name : String) (code : Nat) :=
  sized (identifier name) ++ sized (little 8 1 ++ [code.toUInt8])

/-- The state descriptor for the byte string uses CNTR tag 5. Its separate
    KSV1 storage schema at literal index 5 uses code 6. -/
def stateRows :=
  let rows := fields.map fun a => descriptor a.name (tag a)
  rows.take 4 ++ [descriptor "PoolContract" 5] ++ rows.drop 4

def stateTable (f : File) :=
  (metadata f 10).any fun h => sameBytes h (vector stateRows)

def names : List (Nat × String) := [(30,"name"),(31,"CanTransferAsset"),(33,"invalid")]

/-- Both bindings must use one digest. The child image proof supplies
    the independent equality between that digest and the DLMM file. -/
def poolDigest (f : File) := part f.raw (body f 27 + 1) 32

def importsOK (f : File) :=
  decide (Binding f 27 (poolDigest f) 5 ∧ Binding f 32 (poolDigest f) 1)

def dataOK (f : File) :=
  count f == 34 && stateTable f &&
    (fields.all fun a => decide (typed f a)) &&
    decide (stateKey f 4 "PoolContract" ∧ schema f 5 6) &&
    (names.all fun x => decide (mapName f x.1 x.2)) &&
    (numbers.all fun x => decide (numeric f x.1 x.2)) &&
    (constants.all fun x => decide (scalar f x.1 = some x.2)) &&
    importsOK f

def declared (f : File) : Bool := Id.run do
  let some h := metadata f 11 | return false
  let some (row,rest) := next ⟨h.size - 8,h.raw >>> 64⟩ | return false
  let some last := skip 2 rest | return false
  return h.size ≥ 8 && part h.raw 0 8 == 3 && last.size == 0 &&
    sameBytes row errorTable

/-- This pointer has a two-byte payload length, outside the range of
    the short C10 literal reader. Check the full length and both digests. -/
def errorLiteral (f : File) :=
  Within f 2 ∧ kind f 2 = 0 ∧ size f 2 = 375 ∧
    part f.raw (start f 2) 7 = 0x77010000010900 ∧
    part f.raw (data f 2) 23 = 0x0055a5141a7f75af0051ea29ce670e185b00003054524e ∧
    part f.raw (data f 2 + 23) 8 = 335 ∧ part f.raw (data f 2 + 39) 1 = 2 ∧
    part f.raw (data f 2 + 31) 8 = (crc (contents f 2)).toNat ∧
    part f.raw (data f 2 + 375) 32 = read (PayloadHash.signing (payload f 2)) ∧
    contents f 2 = errorTable ∧ declared f = true

instance (f : File) : Decidable (errorLiteral f) := by
  unfold errorLiteral
  infer_instance

def check (f : File) : Bool :=
  f.owner == CodeSeedBlocks.owner && CodeC10Image.layout f &&
    CodeC10Header.entries (header f) == directory &&
    signatures f && dataOK f && decide (errorLiteral f)

def indices :=
  fields.map CodeData.Field.index ++ (fields.map CodeData.Field.schema).eraseDups ++
    [4,5,27,32,2] ++ names.map Prod.fst ++
    numbers.map Prod.fst ++ constants.map Prod.fst

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

theorem inventory :
    frames.length = 11 ∧ (frames.map entry).Nodup ∧
    fields.length = 13 ∧ stateRows.length = 14 ∧
    fields.map CodeSeedABI.layout = StateLayout.fields CodeSeedBlocks.owner ∧
    (fields.map CodeData.Field.schema).eraseDups = [13,1,7,20] ∧
    indices.length = 34 ∧ indices.Nodup ∧ (∀ i ∈ List.range 34, i ∈ indices) ∧
    [30,31,32,33].map symbol = [31,32,33,34] ∧
    CodeSeedABI.errors.length = 10 ∧ errorTable.length = 335 := by
  decide +kernel

theorem covered (a : Frame) : a ∈ frames := by
  cases a with
  | root action => cases action <;> decide +kernel
  | _ => decide +kernel

structure Verified (f : File) : Prop where
  owner : f.owner = CodeSeedBlocks.owner
  layout : CodeC10Image.layout f = true
  publicRows : CodeC10Header.entries (header f) = directory
  callCount : ∃ h, metadata f 9 = some h ∧ 8 ≤ h.size ∧ part h.raw 0 8 = frames.length
  calls : ∀ a, callable f (shape a) (arguments a) (results a) = true
  extent : count f = 34
  declarations : ∃ h, metadata f 10 = some h ∧ sameBytes h (vector stateRows) = true
  state : ∀ a ∈ fields, typed f a
  pool : stateKey f 4 "PoolContract" ∧ schema f 5 6
  permission : ∀ x ∈ names, mapName f x.1 x.2
  values : ∀ x ∈ numbers, numeric f x.1 x.2
  scalars : ∀ x ∈ constants, scalar f x.1 = some x.2
  bindings : Binding f 27 (poolDigest f) 5 ∧ Binding f 32 (poolDigest f) 1
  errors : errorLiteral f

theorem verified {f : File} (ok : check f = true) : Verified f := by
  simp only [check,signatures,dataOK,stateTable,importsOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    Option.any_eq_true,List.all_eq_true,and_assoc] at ok
  obtain ⟨owner,layout,rows,n,calls,extent,table,state,pool,ty,permission,values,scalars,seed,account,errors⟩ := ok
  exact ⟨owner,layout,rows,n,fun a => calls a (covered a),extent,table,state,⟨pool,ty⟩,permission,values,
    scalars,⟨seed,account⟩,errors⟩

end SoraSwap.CodeC10SeedABI
