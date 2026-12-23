/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StateCatalog
import SoraSwap.StateExamples
import SoraSwap.StatePrincipals
import SoraSwap.AssetPermitExamples

/-! A synthetic four-cell opening for the real push_claim payment site.
    Check sender, owner, asset and quantity together under a single root.
    This is a point-read fixture, not the full branch or an executed claim. -/
namespace SoraSwap.StateClaim
open StatePrincipals (codec owner address custody settlement holder accountPath assetPath holderPath
  accountRaw assetRaw holderRaw)
open StateExamples (path raw label root)
open StateTree (Tree)
open StateRoot (key sharedBits)
open StateJournal (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 7000000
set_option exponentiation.threshold 512

def tree : Tree :=
  .fork 0 (sharedBits (key holderPath) 0) (.entry holderPath holderRaw)
    (.fork 1 (sharedBits (key accountPath) 1)
      (.fork 3 (sharedBits (key accountPath) 3) (.entry accountPath accountRaw) (.entry path raw))
      (.entry assetPath assetRaw))

def db : StatePoint.Store := some tree
def events : List Event :=
  [.get path (some raw),.get holderPath (some holderRaw),.get accountPath (some accountRaw),
    .get assetPath (some assetRaw),.payment]
def proofs := StateOpening.openings db events

def ticket := (AssetPermitExamples.approve owner "push_claim" [⟨"policy_id",.integer⟩]
  [("policy_id","5")] []).ticket
def frame : StateReading.Frame := ⟨ticket,events,[⟨⟨0,label,some (.integer 5)⟩,0⟩]⟩

def ids : AssetInstruction.Resolution 3 :=
  { AssetPermitExamples.resolve with
    account := fun x => if x = custody then some 1 else if x = holder then some 2 else none
    asset := fun x => if x = settlement then some 10 else none }

def resolve (ps : List StatePoint.Proof) :=
  StateReading.resolve codec (fun _ _ _ => none) [frame]
    (StateCatalog.resolve codec (fun a => if a = address then some owner else none) ps events ids)

def check (ps : List StatePoint.Proof) (a : Ledger.Asset) (src dst : Fin 3) (q : Nat) : Bool :=
  let site : AssetPath.Site :=
    ⟨["cover.policy_manager.move_asset#0","cover.policy_manager.pay_claim#0",root],0,.transfer⟩
  let op := Ledger.Op.mk a (.transfer src dst q)
  (AssetBinding.bind AssetBindings.all site).any fun b =>
    AssetPrincipal.check (resolve ps) ticket b 0 op && AmountBinding.check (resolve ps) ticket b 0 op

theorem indexed : StateIndex.Indexed 0 tree := by
  simp only [tree,StateIndex.Indexed,StateIndex.side,StateIndex.entries,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide +kernel

theorem opening :
    StateJournal.accepts (StatePoint.commitment db) proofs events = true ∧
    StateReading.ready codec frame = true ∧
    ticket.check AssetPermitExamples.network AssetPermitExamples.users AssetSignatures.all = true := by
  decide +kernel

theorem operands :
    check proofs 10 1 2 (17 * 10^28) = true ∧
    check proofs 10 1 0 (17 * 10^28) = false ∧
    check proofs 10 2 1 (17 * 10^28) = false ∧
    check proofs 11 1 2 (17 * 10^28) = false ∧
    check proofs 10 1 2 (17 * 10^28 + 1) = false ∧
    check [] 10 1 2 (17 * 10^28) = false := by
  decide +kernel

end SoraSwap.StateClaim
