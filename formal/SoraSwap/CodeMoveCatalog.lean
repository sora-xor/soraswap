/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMovePaths
import SoraSwap.CodeOrigins

/-!
Match the transfer PCs, parameters and argument expressions of the executed
programs to all private move cards and to the physical-site source theorem.
-/
namespace SoraSwap.CodeMoveCatalog
open CodeMoveSpec (Kind kinds Flags)
open CodeMoveBlocks (site words)
open CodeCatalog (Card book)
open CodeMoveImage (Bundle Verified)
open CodePolicy (Loaded)
open CodeMoveMachine (interpret)
open CodeMoveTrace (trace)

def row (c : Card) :=
  (c.name,c.owner,c.pc,c.op,CodeHelper.params c,c.terms)

def key (k : Kind) :=
  (k.name,(site k).owner,(site k).transfer,AssetAccess.Op.transfer,k.params,k.terms)

set_option synthInstance.maxSize 512 in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem addresses :
    (book.filter CodeHelper.helper).map row = kinds.map key ∧
    (kinds.map fun k => ((site k).owner,(site k).transfer)).Nodup := by decide +kernel

variable {files : List Loaded} {x : Loaded} {k : Kind} {c : Card}

theorem covered (ok : Bundle files) (mem : x ∈ files) (here : c ∈ CodeEntry.cards x)
    (helper : CodeHelper.helper c = true) :
    ∃ j, row c = key j ∧ Verified x.file j ∧
        ∀ b, interpret x.file j b = some (trace j b) := by
  have card := CodeEntry.member.mp here
  have hit := List.mem_map_of_mem (f := row) (List.mem_filter.mpr ⟨card.1,helper⟩)
  rw [addresses.1] at hit
  obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
  have owner := congrArg (fun r => r.2.1) eq
  have image := ok.all j x mem (card.2.symm.trans owner.symm)
  exact ⟨j,eq.symm,image,CodeMoveTrace.executed image⟩

theorem instruction (k : Kind) :
    (site k).entry ≤ (site k).transfer ∧
    (words k)[(site k).transfer - (site k).entry]? = some 0x6000002c := by
  cases k <;> decide +kernel

theorem physical (image : Verified x.file k) :
    CodePhysical.Has x (site k).transfer (CodePolicy.number .transfer) := by
  obtain ⟨le,read⟩ := instruction k
  obtain ⟨lt,word⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨size,loaded⟩ := CodeMoveImage.fetched image lt
  rw [Nat.add_sub_of_le le,word] at loaded
  rw [Nat.add_sub_of_le le] at size
  refine ⟨size,?_,by decide⟩
  rw [CodeFlow.instruction,loaded]
  rfl

theorem source {entries hash dir} (origins : CodeOrigins.Result files entries hash dir)
    (mem : x ∈ files) (image : Verified x.file k) :
    ∃ card, CodeOrigins.Bound x card ∧ CodeHelper.helper card = true ∧ row card = key k := by
  obtain ⟨card,bound,pc,_⟩ := origins.direct x mem _ .transfer (physical image)
  have hit := List.mem_map_of_mem (f := key) (CodeMoveSpec.complete k)
  rw [← addresses.1] at hit
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp hit
  obtain ⟨member,helper⟩ := List.mem_filter.mp hd
  obtain ⟨found,owner⟩ := CodeEntry.member.mp bound.member
  have name := congrArg (fun r => r.2.1) eq
  have address := congrArg (fun r => r.2.2.1) eq
  have same := CodeOrigins.address found member
    ((owner.trans image.owner).trans name.symm) (pc.trans address.symm)
  exact ⟨card,bound,same.symm ▸ helper,same.symm ▸ eq⟩

end SoraSwap.CodeMoveCatalog
