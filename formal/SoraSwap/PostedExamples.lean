/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermitExamples
import SoraSwap.PostedHistory

/-!
Common machinery for synthetic request books with distinct methods.
Prove the actual request filter is a singleton from decoded methods,
without unfolding the request codec for every pair of fixtures.
-/
namespace SoraSwap.PostedExamples
open AssetPermitExamples (network users resolve run singleton)
open AssetPermit (Approval matchesRequest)
open PostedHistory (Policy lookup lookup_iff batch)

structure Item where
  approval : Approval 3
  ops : List (Ledger.Op 3)
  accepted : CanonicalRequest.Valid approval.ticket.request
  compiled : run approval = some ops

def policy (items : List Item) : Policy 3 :=
  ⟨network,users,resolve,items.map Item.approval⟩

def allow : Ledger.Admit 3 := fun _ _ => true

def call (i : Item) (auth : Ledger.Admit 3 := allow) : MultiSigner.Call 3 :=
  ⟨⟨⟨i.approval.ticket.signature.root,true,.assetOps,.write .transfer⟩,auth,i.ops⟩,
    some (i.approval.ticket.key,⟨i.approval.ticket.request,i.accepted⟩)⟩

def method (a : Approval 3) := a.ticket.method

private theorem valid (i : Item) :
    AssetIntent.Valid network users AssetSignatures.all i.approval.ticket := by
  have yes := i.compiled
  rw [singleton] at yes
  exact (AssetPermit.compile_iff.mp yes).1

theorem selected {items : List Item} {i : Item}
    (distinct : ((policy items).approvals.map method).Nodup) (mem : i ∈ items)
    (auth : Ledger.Admit 3 := allow) :
    lookup (policy items) (batch (call i auth)) = some i.approval := by
  have compiled := i.compiled
  rw [singleton] at compiled
  obtain ⟨typed,issued⟩ := AssetPermit.compile_iff.mp compiled
  refine lookup_iff.mpr ⟨_,_,rfl,rfl,?_,typed,issued⟩
  let matchI : Approval 3 → Bool := matchesRequest i.approval.ticket.key i.approval.ticket.request
  let ys := (policy items).approvals.filter matchI
  have present : i.approval ∈ (policy items).approvals := List.mem_map_of_mem mem
  have found : i.approval ∈ ys := List.mem_filter.mpr ⟨present,decide_eq_true ⟨rfl,rfl⟩⟩
  have unique (b : Approval 3) (hb : b ∈ ys) : b = i.approval := by
    obtain ⟨inside,eq⟩ := List.mem_filter.mp hb
    apply AssetABI.unique distinct inside present
    have req := (of_decide_eq_true eq).2
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inside
    have same : j.approval.ticket.fields = i.approval.ticket.fields := by
      rw [AssetIntent.Ticket.fields,req]; rfl
    exact Option.some.inj ((valid j).entry.symm.trans (same.symm ▸ typed.entry))
  have nd : (ys.map method).Nodup := (List.filter_sublist.map method).nodup distinct
  change ys = [i.approval]
  cases h : ys with
  | nil => rw [h] at found; contradiction
  | cons b bs =>
    have head := unique b (by rw [h]; exact .head _)
    subst b
    cases bs with
    | nil => rfl
    | cons a as =>
      have rest := unique a (by rw [h]; exact .tail _ (.head _))
      subst a
      simp [h] at nd

end SoraSwap.PostedExamples
