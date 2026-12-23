/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedImage
import SoraSwap.CodeDigest
import SoraSwap.CodeTargets
import SoraSwap.CodePoolBundle

/-! Use the shared complete-image digest and child-directory proof.
Both nested operations select the same deployed pool receiver key.
The runtime still needs the deployment to bind that key to the checked pool. -/
namespace SoraSwap.CodeSeedLink
open CodePolicy (Loaded)
open CodeLink (Call)
open CodeTargets (Directory Receiver Linked)
open CodeSeedBlocks (owner)
open CodeDigest (hash)
open AssetAccess (Entry)

inductive Target where
  | seed | account
  deriving DecidableEq, Repr

def Target.pc : Target → Nat
  | .seed => 685
  | .account => 867

def Target.binding : Target → Nat
  | .seed => 27
  | .account => 33

def Target.ordinal : Target → Nat
  | .seed => 5
  | .account => 1

def Target.signature : Target → CodeSignature.Signature
  | .seed => ⟨"seed_launchpad_liquidity",29616,2,1,false⟩
  | .account => ⟨"execution_account",13328,0,1,true⟩

def Target.offset : Target → Nat
  | .seed => 112
  | .account => 80

def Target.name (t : Target) := CodePoolABI.owner ++ "." ++ t.signature.method

def Same (t : Target) (c : Call) :=
  c.site.pc = t.pc ∧ c.site.name = t.name ∧ c.shape.key = 4 ∧ c.shape.schema = 5 ∧
    c.shape.binding = t.binding ∧ c.shape.offset = t.offset ∧ c.ordinal = t.ordinal ∧
    c.sig = t.signature

instance (t : Target) (c : Call) : Decidable (Same t c) := by unfold Same; infer_instance

def reviewed (dir : Directory) (x : Loaded) :=
  x.file.owner != owner ||
    (x.directory.any (fun r => CodeFlow.within (CodeFlow.need 0xa9) r.mask) &&
     match dir x.file with
     | none => false
     | some y =>
       y.child.file.owner == CodePoolABI.owner && y.group.key == "PoolContract" &&
       [Target.seed,.account].all fun t => y.group.calls.any fun c => decide (Same t c))

variable {files : List Loaded} {entries : List Entry} {dir : Directory} {x : Loaded}

structure Resolved (entries : List Entry) (dir : Directory) (x : Loaded) (y : Receiver)
    (t : Target) : Prop where
  call : ∃ c ∈ y.group.calls, Same t c ∧
    CodeLink.Bound x.file y.child.file entries (hash y.child.file) y.group c
  method : CodeTargets.resolve hash dir x.file t.pc = some t.name
  literal : CodeBinding.decode x.file t.binding = some ⟨hash y.child.file,t.ordinal⟩
  signature : CodeSignature.inspect y.child.file t.ordinal = some t.signature

structure Bundle (files : List Loaded) (entries : List Entry) (dir : Directory) : Prop where
  programs : CodeSeedImage.Bundle files entries
  linked : ∀ x ∈ files, x.file.owner = owner →
    ∃ y, Linked files entries hash dir x y ∧ y.group.key = "PoolContract" ∧
      CodePoolBundle.Checked y.child ∧ ∀ t, Resolved entries dir x y t

theorem verified (programs : CodeSeedImage.Bundle files entries)
    (pools : CodePoolBundle.Bundle files entries)
    (targets : CodeTargets.All files entries hash dir files)
    (ok : files.all (reviewed dir) = true) : Bundle files entries dir := by
  refine ⟨programs,fun x mem who => ?_⟩
  have check := List.all_eq_true.mp ok x mem
  simp only [reviewed,who,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.any_eq_true] at check
  cases CodeTargets.review targets mem with
  | leaf vacant =>
    obtain ⟨r,inside,yes⟩ := check.1
    simpa [yes] using List.all_eq_true.mp vacant r inside
  | @parent y link =>
    have clean := check.2
    simp only [link.selected,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.any_eq_true,
      decide_eq_true_eq] at clean
    obtain ⟨⟨pool,key⟩,all⟩ := clean
    refine ⟨y,link,key,pools.all _ (List.mem_of_getElem? link.included) pool,fun t => ?_⟩
    obtain ⟨c,inside,same⟩ := all t (by cases t <;> simp)
    have bound := link.calls c inside
    have desc := same
    obtain ⟨pc,name,_,_,binding,_,index,sig⟩ := same
    refine ⟨⟨c,inside,desc,bound⟩,?_,?_,?_⟩
    · simpa only [pc,name] using CodeTargets.resolved link inside
    · simpa only [binding,index] using bound.binding
    · simpa only [index,sig] using bound.signature

end SoraSwap.CodeSeedLink
