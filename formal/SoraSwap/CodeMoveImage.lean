/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveError

/-!
Tie each private transfer helper to the owning image, exact instruction
stream, argument and result types, literals and storage layout. Require
all fifteen owners and check every occurrence of each in the bundle.
-/
namespace SoraSwap.CodeMoveImage
open CodeImage (File text)
open CodePolicy (Loaded)
open CodeMoveBlocks (site contents words trap exitCode)
open CodeMoveSpec (Kind kinds)
open CodeQuoteLiterals (numeric)

def arguments : Kind → List NoritoChecksum.Bytes
  | .cover | .options => [[5,7],[5,7],[5,2]]
  | .margin => [[5,6],[5,7],[5,7],[5,2]]
  | .perps => [[5,7],[5,7],[5,8],[5,0]]
  | _ => [[5,7],[5,7],[5,8],[5,2]]

def frame : Kind → Nat
  | .cover | .options | .seed => 64
  | _ => 80

def abi (f : File) (k : Kind) :=
  CodeRouteRecord.callable f ⟨(site k).entry,frame k,(arguments k).length,1⟩ (arguments k) [[6]]

def data (f : File) (k : Kind) :=
  match k with
  | .cover =>
    decide (CodeData.valid f ⟨46,"CoverSettlementAsset",none,47,.asset⟩)
  | .options =>
    decide (CodeData.valid f ⟨50,"OptFactorySettlementAsset",none,51,.asset⟩)
  | .margin =>
    decide (CodeData.valid f ⟨33,"MarketCollateralAsset",some 0,34,.asset⟩ ∧
      CodeData.mapName f 23 "MarketCollateralVault" ∧
      (⟨"MarketCollateralVault",some .name,.scalar .account⟩ : StateLayout.Field) ∈
        StateLayout.fields f.owner)
  | _ => true

def numbers (f : File) (k : Kind) :=
  match k with
  | .cover | .margin | .operators => true
  | .perps => decide (numeric f 0 ⟨.integer,0,0⟩ ∧ numeric f 189 ⟨.quantity,0,0⟩ ∧
      CodeBinding.scalar f 15 = some k.error)
  | _ => decide (numeric f (site k).zero ⟨.quantity,0,0⟩)

def check (f : File) (k : Kind) :=
  f.owner == (site k).owner && CodeMoveBlocks.check f k && abi f k &&
    CodeBinding.scalar f (site k).count == some 1 && data f k && numbers f k &&
    CodeMoveError.check f k

structure Verified (f : File) (k : Kind) : Prop where
  owner : f.owner = (site k).owner
  extent : (site k).entry + (words k).length ≤ (text f).size
  code : contents f k = words k
  failure : exitCode f k = if k = .seed then [] else trap
  before : k ≠ .seed → (site k).handler + trap.length ≤ (site k).entry
  signature : abi f k = true
  count : CodeBinding.scalar f (site k).count = some 1
  reads : data f k = true
  literals : numbers f k = true
  errors : k ≠ .seed → CodeMoveError.bound f k

theorem verified {f : File} {k : Kind} (ok : check f k = true) : Verified f k := by
  simp only [check,CodeMoveBlocks.check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨name,⟨⟨size,code,tail⟩,sep⟩⟩,sig⟩,count⟩,reads⟩,nums⟩,errors⟩ := ok
  exact ⟨name,size,code,tail,fun ne => sep.resolve_left ne,sig,count,reads,nums,
    CodeMoveError.named errors⟩

theorem fetched {f : File} {k : Kind} (image : Verified f k) {i : Nat}
    (live : i < (words k).length) :
    (site k).entry+i < (text f).size ∧
    CodeFlow.fetch (text f) ((site k).entry+i) = (words k)[i] := by
  refine ⟨Nat.lt_of_lt_of_le (Nat.add_lt_add_left live _) image.extent,?_⟩
  have same := congrArg (fun a => a[i]?) image.code
  simpa [contents,CodeFillBlocks.slice,List.getElem?_map,List.getElem?_range,live] using same

def scan (files : List Loaded) (k : Kind) :=
  (files.any fun x => x.file.owner == (site k).owner) &&
    files.all fun x => x.file.owner != (site k).owner || check x.file k

structure Bundle (files : List Loaded) : Prop where
  present : ∀ k, ∃ x ∈ files, Verified x.file k
  all : ∀ k, ∀ x ∈ files, x.file.owner = (site k).owner → Verified x.file k

theorem listed (k : Kind) : k ∈ kinds := by cases k <;> decide

theorem bundled {files : List Loaded} (ok : kinds.all (scan files) = true) : Bundle files := by
  have pass (k : Kind) := List.all_eq_true.mp ok k (listed k)
  simp only [scan,Bool.and_eq_true,Bool.or_eq_true,List.any_eq_true,List.all_eq_true,
    bne_iff_ne,beq_iff_eq] at pass
  have all (k : Kind) (x : Loaded) (mem : x ∈ files) (name : x.file.owner = (site k).owner) :=
    verified (((pass k).2 x mem).resolve_left (fun ne => ne name))
  refine ⟨fun k => ?_,all⟩
  obtain ⟨x,mem,name⟩ := (pass k).1
  exact ⟨x,mem,all k x mem name⟩

end SoraSwap.CodeMoveImage
