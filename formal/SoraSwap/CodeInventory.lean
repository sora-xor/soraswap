/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeValueReceipt
import SoraSwap.CodeLookups
import SoraSwap.CodeSaleReceipt
import SoraSwap.CodeHelperScope
import SoraSwap.CodeComputed

/-!
Partition all direct writes. For both a source write and a physical
instruction, produce the proof for that particular selection, including
its activation or helper context. No class for unrecognized writes.
-/
namespace SoraSwap.CodeInventory
open CodeCatalog (Card book)
open CodePolicy (Loaded number)
open CodeTargets (Hash Directory)
open CodeOrigins (Bound)
open AssetAccess (Entry)

def plain := book.filter CodeHelperScope.plain
def computed := [CodeComputed.card .margin,CodeComputed.card .perps]
def swaps := [CodeSwap.debit true,CodeSwap.credit true,CodeSwap.debit false,CodeSwap.credit false]
def sale := [CodeSale.registration,CodeSale.issuance]
def inventory := plain ++ computed ++ swaps ++ sale ++ CodeRecipes.projected

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem partition :
    [plain,computed,swaps,sale,CodeRecipes.projected].map List.length = [13,2,4,2,21] ∧
    inventory.Nodup ∧ inventory ⊆ book ∧ book ⊆ inventory ∧
    (inventory.flatMap Card.terms).length = 162 ∧
    (inventory.flatMap CodeInputs.remaining).length = 50 := by
  decide +kernel

def Classified (x : Loaded) (hash : Hash) (dir : Directory) (c : Card) :=
  (CodeHelperScope.plain c = true ∧ ∃ p, CodeHelper.Matches x c p) ∨
  (∃ k, c = CodeComputed.card k ∧ CodeComputed.Verified x k) ∨
  (∃ side, (c = CodeSwap.debit side ∨ c = CodeSwap.credit side) ∧ CodeSwap.Route x hash dir side) ∨
  (c ∈ sale ∧ CodeSale.Verified x ∧ Bound x CodeSale.registration ∧ Bound x CodeSale.issuance) ∨
  (c ∈ CodeRecipes.projected ∧ ∃ j, ∀ found, ∃ g, CodeResolved.Site x c j found g)

variable {files : List Loaded} {bundle : List Entry} {hash : Hash} {dir : Directory}

structure All (files : List Loaded) (bundle : List Entry) (hash : Hash) (dir : Directory) : Prop where
  source : ∀ f ∈ AssetBindings.all, ∀ i w, f.writes[i]? = some w →
    ∃ x ∈ files, ∃ c, Bound x c ∧ c.source = (f.name,i,w) ∧ Classified x hash dir c
  direct : ∀ x ∈ files, ∀ pc op, CodePhysical.Has x pc (number op) →
    ∃ c, Bound x c ∧ c.pc = pc ∧ c.op = op ∧ Classified x hash dir c
  users : CodeUser.All files
  returns : CodeReturns.All files
  lookups : CodeLookups.All files
  roots : CodeOrigins.Result files bundle hash dir

theorem verified (code : CodeOrigins.Result files bundle hash dir) (aliases : CodeUser.All files)
    (returns : CodeReturns.All files) (router : CodeSwap.All files hash dir)
    (special : CodeComputed.All files) (issued : CodeSale.All files)
    (track : CodeTrack.All files) (paths : CodeWalk.All files) (data : CodeData.All files)
    (ranks : CodeRanks.All files) : All files bundle hash dir := by
  have classify (x : Loaded) (mem : x ∈ files) (c : Card) (bound : Bound x c) :
      Classified x hash dir c := by
    obtain ⟨member,owner⟩ := CodeEntry.member.mp bound.member
    have listed := partition.2.2.2.1 member
    simp only [inventory,List.mem_append] at listed
    rcases listed with (((base | calcCard) | pool) | issue) | values
    · have basic := (List.mem_filter.mp base).2
      exact Or.inl ⟨basic,bound.helper (Bool.and_eq_true_iff.mp basic).1⟩
    · right; left
      simp only [computed,List.mem_cons,List.not_mem_nil,or_false] at calcCard
      rcases calcCard with rfl | rfl
      · exact ⟨.margin,rfl,special x mem _ owner.symm⟩
      · exact ⟨.perps,rfl,special x mem _ owner.symm⟩
    · right; right; left
      simp only [swaps,List.mem_cons,List.not_mem_nil,or_false] at pool
      rcases pool with rfl | rfl | rfl | rfl
      · exact ⟨true,.inl rfl,router x mem owner.symm true⟩
      · exact ⟨true,.inr rfl,router x mem owner.symm true⟩
      · exact ⟨false,.inl rfl,router x mem owner.symm false⟩
      · exact ⟨false,.inr rfl,router x mem owner.symm false⟩
    · right; right; right; left
      refine ⟨issue,CodeSale.sites issued code mem ?_⟩
      simp only [sale,List.mem_cons,List.not_mem_nil,or_false] at issue
      rcases issue with rfl | rfl <;> exact owner.symm
    · right; right; right; right
      exact ⟨values,CodeResolved.resolve track paths data ranks mem bound values⟩
  refine ⟨?_,?_,aliases,returns,CodeLookups.verified track paths ranks data,code⟩
  · intro f listed i w hit
    obtain ⟨x,mem,c,bound,name,ordinal,kind⟩ := code.source _ listed i w hit
    exact ⟨x,mem,c,bound,by rw [Card.source,name,ordinal,kind],classify x mem c bound⟩
  · intro x mem pc op hit
    obtain ⟨c,bound,atPC,kind⟩ := code.direct x mem pc op hit
    exact ⟨c,bound,atPC,kind,classify x mem c bound⟩

end SoraSwap.CodeInventory
